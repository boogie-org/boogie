using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using Core;
using Microsoft.Boogie;
using TestUtil;
using NUnit.Framework;

namespace CoreTests
{
  [TestFixture]
  public class LambdaLifting
  {
    // Structural equality ignores a quantifier's triggers. Two quantifiers that differ only there cannot be written
    // in a source program, since each has its own bound variables, but a client can build them.
    [Test]
    public void QuantifiersThatDifferOnlyInTheirTriggers()
    {
      var options = new CommandLineOptions(TextWriter.Null, new ConsolePrinter());
      var program = ProgramLoader.LoadProgramFrom(options, @"
function f(int): int;
function g(int, int): int;
procedure P(a: int, b: int, c: int)
{
  var s: [int]bool;
  s := (lambda x: int ::
    (forall w: int :: {g(w, a)} f(w) > x) && (forall w: int :: {g(w, b)} f(w) > x) && c <= x);
}");
      var assignment = program.Implementations.Single().Blocks.SelectMany(block => block.Cmds).OfType<AssignCmd>().Single();
      var conjuncts = ((NAryExpr)((LambdaExpr)assignment.Rhss.Single()).Body).Args;
      var quantifiers = ((NAryExpr)conjuncts[0]).Args.Cast<ForallExpr>().ToList();
      var (first, second) = (quantifiers[0], quantifiers[1]);
      second.Dummies = first.Dummies;
      second.Body = first.Body;
      ((IdentifierExpr)((NAryExpr)second.Triggers.Tr[0]).Args[0]).Decl = first.Dummies[0];
      Assert.AreEqual(first, second);

      LambdaHelper.ExpandLambdas(options, program);

      Assert.AreEqual("lambda#0(a, b, c)", assignment.Rhss.Single().ToString());
      var axiom = program.TopLevelDeclarations.OfType<Function>().Single(fn => fn.Name == "lambda#0").DefinitionAxiom;
      var definition = axiom.Expr.ToString();
      StringAssert.Contains("{ g(w, l#0) }", definition);
      StringAssert.Contains("{ g(w, l#1) }", definition);
      StringAssert.Contains("l#2 <= x", definition);
    }

    private const string Header = @"
function f(int): int;
function g(int, int): int;
var k: bool;
procedure P(a: int, b: int, c: int)
{
  var s: [int]bool;
  s := ";

    private static (Program, AssignCmd, LambdaExpr) Load(CommandLineOptions options, string lambda)
    {
      var program = ProgramLoader.LoadProgramFrom(options, Header + lambda + ";\n}");
      var assignment = program.Implementations.Single().Blocks.SelectMany(block => block.Cmds).OfType<AssignCmd>().Single();
      return (program, assignment, (LambdaExpr)assignment.Rhss.Single());
    }

    private class Collector : StandardVisitor
    {
      public readonly List<LiteralExpr> Literals = new();
      public readonly List<QKeyValue> Attributes = new();

      public override Expr VisitLiteralExpr(LiteralExpr node)
      {
        Literals.Add(node);
        return node;
      }

      public override QKeyValue VisitQKeyValue(QKeyValue node)
      {
        Attributes.Add(node);
        return node;
      }
    }

    // Lifts the lambda without the duplication by LambdaHelper, which gives each occurrence of a node its own copy.
    // The one literal of the body also becomes the argument of each {:p ...}.
    private static (string Call, string Definition) LiftWithSharedLiteral(string text)
    {
      var options = new CommandLineOptions(TextWriter.Null, new ConsolePrinter());
      var (_, _, lambda) = Load(options, text);
      var collector = new Collector();
      collector.Visit(lambda.Body);
      var literal = collector.Literals.Single();
      Assert.IsNotEmpty(collector.Attributes);
      foreach (var attribute in collector.Attributes)
      {
        Assert.AreEqual("p", attribute.Key);
        attribute.ClearParams();
        attribute.AddParam(literal);
      }

      var axioms = new List<Axiom>();
      var call = new MaxHolesLambdaLifter(lambda, new LiftedLambdas(), "lifted", new List<Function>(), axioms, options)
        .VisitLambdaExpr(lambda);
      return (call.ToString(), axioms.Single().Expr.ToString());
    }

    // A literal is not a hole where it is an attribute's argument, and it is one elsewhere, also if both are one node.
    [TestCase("(lambda x: int :: (forall w: int :: {:p 0} f(w) > x) && a <= x && x != 7 && b <= x)",
      "lifted(a, 7, b)", new[] {"{:p 7}", "l#0 <= x", "x != l#1", "l#2 <= x"})]
    [TestCase("(lambda x: int :: a <= x && x != 7 && (forall w: int :: {:p 0} f(w) > x) && b <= x)",
      "lifted(a, 7, b)", new[] {"{:p 7}", "l#0 <= x", "x != l#1", "l#2 <= x"})]
    [TestCase("(lambda x: int :: (exists w: int :: {:p 0} f(w) > x && x != 7 && a <= x) && b <= x)",
      "lifted(7, a, b)", new[] {"{:p 7}", "x != l#0", "l#1 <= x", "l#2 <= x"})]
    [TestCase("(lambda x: int :: (var y := x; y != 7 && a <= y) && (var z := x; {:p 0} z <= b))",
      "lifted(7, a, b)", new[] {"{:p 7}", "y != l#0", "l#1 <= y", "z <= l#2"})]
    [TestCase("(lambda x: int :: (forall w: int :: {:p 0} f(w) > x && a <= x) && (exists w: int :: {:p 0} f(w) > x && b <= x) && x != 7)",
      "lifted(a, b, 7)", new[] {"(forall w: int :: {:p 7}", "(exists w: int :: {:p 7}", "l#0 <= x", "l#1 <= x", "x != l#2"})]
    [TestCase("(lambda x: int :: x != 7 && (forall w: int :: {:p 0} f(w) > x && a <= x) && (exists w: int :: {:p 0} f(w) > x && b <= x))",
      "lifted(7, a, b)", new[] {"(forall w: int :: {:p 7}", "(exists w: int :: {:p 7}", "x != l#0", "l#1 <= x", "l#2 <= x"})]
    [TestCase("(lambda x: int :: {:q 5} {:r b, 6} (forall w: int :: {:p 0} f(w) > x) && x != 7 && a <= x)",
      "lifted(5, b, 6, 7, a)", new[] {"{:q l#0} {:r l#1, l#2}", "{:p 7}", "x != l#3", "l#4 <= x"})]
    public void ALiteralSharedByAnAttributeAndTheBody(string lambda, string call, string[] definition)
    {
      var result = LiftWithSharedLiteral(lambda);
      Assert.AreEqual(call, result.Call);
      foreach (var part in definition)
      {
        StringAssert.Contains(part, result.Definition);
      }
    }

    private class TrueReplacer : StandardVisitor
    {
      private readonly Expr replacement;

      public TrueReplacer(Expr replacement)
      {
        this.replacement = replacement;
      }

      public override Expr VisitLiteralExpr(LiteralExpr node)
      {
        return node.IsTrue ? replacement : node;
      }
    }

    // Other nodes can be shared as well. The one for "shared" is used three times, once in an attribute.
    [TestCase("g(a, b) > 0", "lambda#0(g(a, b) > 0, g(a, b) > 0, g(a, b) > 0, c)",
      "l#0", "l#1", "l#2", "l#3")]
    [TestCase("g(x, a) > b", "lambda#0(a, b, a, b, a, b, c)",
      "g(x, l#0) > l#1", "g(x, l#2) > l#3", "g(x, l#4) > l#5", "l#6")]
    [TestCase("(forall v: int :: {:p 3} {g(v, a)} f(v) > x && b <= x)", "lambda#0(b, a, b, a, b, a, c)",
      "(forall v: int :: {:p 3} { g(v, l#1) } f(v) > x && l#0 <= x)",
      "(forall v: int :: {:p 3} { g(v, l#3) } f(v) > x && l#2 <= x)",
      "(forall v: int :: {:p 3} { g(v, l#5) } f(v) > x && l#4 <= x)", "l#6")]
    [TestCase("(var y := x; {:p a} g(y, b) > x)", "lambda#0(b, a, b, a, b, a, c)",
      "(var y := x; {:p l#1} g(y, l#0) > x)", "(var y := x; {:p l#3} g(y, l#2) > x)",
      "(var y := x; {:p l#5} g(y, l#4) > x)", "l#6")]
    [TestCase("false", "lambda#0(false, false, c)", "l#0", "false", "l#1", "l#2")]
    [TestCase("old(k)", "lambda#0(old(k), old(k), old(k), c)", "l#0", "l#1", "l#2", "l#3")]
    public void ANodeSharedByAnAttributeAndTheBody(string shared, string call, string first, string second, string third,
      string last)
    {
      var options = new CommandLineOptions(TextWriter.Null, new ConsolePrinter());
      var (program, assignment, lambda) =
        Load(options, $"(lambda x: int :: {shared} && (forall w: int :: {{:p 0}} f(w) > x) && true && c <= x)");
      // ((shared && forall) && true) && c <= x
      var left = (NAryExpr)((NAryExpr)((NAryExpr)lambda.Body).Args[0]).Args[0];
      var attributes = ((ForallExpr)left.Args[1]).Attributes;
      attributes.ClearParams();
      attributes.AddParam(left.Args[0]);
      new TrueReplacer(left.Args[0]).Visit(lambda.Body);

      LambdaHelper.ExpandLambdas(options, program);

      Assert.AreEqual(call, assignment.Rhss.Single().ToString());
      var axiom = program.TopLevelDeclarations.OfType<Function>().Single(fn => fn.Name == "lambda#0").DefinitionAxiom;
      StringAssert.Contains(
        $"{first} && (forall w: int :: {{:p {second}}} f(w) > x) && {third} && {last} <= x", axiom.Expr.ToString());
    }

    private static readonly IdentifierExpr a = Identifier("a");
    private static readonly IdentifierExpr b = Identifier("b");

    private static IdentifierExpr Identifier(string name)
    {
      return Expr.Ident(Dummy(name));
    }

    private static Variable Dummy(string name)
    {
      return new BoundVariable(Token.NoToken, new TypedIdent(Token.NoToken, name, Microsoft.Boogie.Type.Int));
    }

    // Fills the holes a and b of a + b
    private static string Fill(params Expr[] replacements)
    {
      var templates = new Dictionary<Absy, LambdaLiftingTemplate>(ReferenceEqualityComparer.Instance)
      {
        [a] = new TemplateNoBoundVariables(a),
        [b] = new TemplateNoBoundVariables(b)
      };
      var dummies = replacements.Select((_, i) => Dummy("l" + i)).ToList();
      return LambdaLiftingMaxHolesFiller.Fill(templates, replacements.ToList(), dummies, Expr.Add(a, b), null).ToString();
    }

    [Test]
    public void HolesAreFilledInOrder()
    {
      Assert.AreEqual("l0 + l1", Fill(a, b));
    }

    [Test]
    public void AMismatchOfHolesAndReplacementsIsAnError()
    {
      Assert.Throws<InvalidOperationException>(() => Fill(b, a));
      Assert.Throws<InvalidOperationException>(() => Fill(a));
      Assert.Throws<InvalidOperationException>(() => Fill(a, b, b));
    }
  }
}
