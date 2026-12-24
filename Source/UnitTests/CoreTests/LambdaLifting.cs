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
