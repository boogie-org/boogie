using System.Collections.Generic;
using System.IO;
using System.Linq;
using Microsoft.Boogie;
using NUnit.Framework;

namespace CoreTests
{
  [TestFixture]
  public class LambdaLiftingTokens
  {
    [TestCase(false, TestName = "MaxHolesLambdaLifting")]
    [TestCase(true, TestName = "FreeVarLambdaLifting")]
    public void LiftingALambdaLeavesTokensAlone(bool freeVarLambdaLifting)
    {
      var options = CommandLineOptions.FromArguments(TextWriter.Null);
      options.FreeVarLambdaLifting = freeVarLambdaLifting;
      options.TraceVerify = true; // also prints the lifted functions and axioms

      // axiom (lambda x: int :: x == 0)[0], built in code: a parsed "int" would not be Type.Int
      var x = new BoundVariable(Token.NoToken, new TypedIdent(Token.NoToken, "x", Type.Int));
      var body = Expr.Eq(new IdentifierExpr(Token.NoToken, x), Expr.Literal(0));
      var lambdaToken = new Token();
      var lambda = new LambdaExpr(lambdaToken, new List<TypeVariable>(), new List<Variable> { x }, null, body);
      var program = new Program();
      program.AddTopLevelDeclaration(new Axiom(Token.NoToken, Expr.Select(lambda, Expr.Literal(0))));
      Assert.AreEqual(0, program.Resolve(options));
      Assert.AreEqual(0, program.Typecheck(options));

      var intToken = Type.Int.tok;
      LambdaHelper.ExpandLambdas(options, program);
      var liftedAxiom = program.Axioms.Last();

      Assert.AreSame(intToken, Type.Int.tok);
      Assert.AreSame(lambdaToken, liftedAxiom.tok);
    }
  }
}
