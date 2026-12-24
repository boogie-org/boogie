using System;
using System.Collections.Generic;
using System.Linq;
using Microsoft.Boogie;

namespace Core
{
  /// <summary>
  /// Traverses an expression, replacing all holes with bound variables taken from the <see cref="_replDummies"/>
  /// queue. The holes must come up in the order of their replacement expressions in that queue; a mismatch would give
  /// a hole the value of another one, so it is an error.
  /// </summary>
  class LambdaLiftingMaxHolesFiller : StandardVisitor
  {
    private readonly IReadOnlyDictionary<Absy, LambdaLiftingTemplate> _templates;
    private readonly QKeyValue _lambdaAttrs;
    private readonly Queue<(Expr Replacement, Variable Dummy)> _replDummies;

    private LambdaLiftingMaxHolesFiller(IReadOnlyDictionary<Absy, LambdaLiftingTemplate> templates,
      IEnumerable<(Expr, Variable)> replDummies, QKeyValue lambdaAttrs)
    {
      _templates = templates;
      _lambdaAttrs = lambdaAttrs;
      _replDummies = new Queue<(Expr, Variable)>(replDummies);
    }

    public static Expr Fill(IReadOnlyDictionary<Absy, LambdaLiftingTemplate> templates,
      List<Expr> replacements,
      List<Variable> replDummies,
      Expr expr, QKeyValue lambdaAttrs)
    {
      var filler = new LambdaLiftingMaxHolesFiller(templates, replacements.Zip(replDummies), lambdaAttrs);
      var result = filler.VisitExpr(expr);
      if (filler._replDummies.Count > 0)
      {
        throw new InvalidOperationException(
          $"lambda lifting: no hole found for the replacement {filler._replDummies.Peek().Replacement}");
      }

      return result;
    }

    private bool GetReplacementVariable(Expr node, out Variable variable)
    {
      variable = null;
      if (!_templates.TryGetValue(node, out var template) || template is not TemplateNoBoundVariables hole)
      {
        return false;
      }

      if (!_replDummies.TryDequeue(out var next) || !ReferenceEquals(next.Replacement, hole.GetReplacement()))
      {
        throw new InvalidOperationException($"lambda lifting: the hole {node} is not the next one to be replaced");
      }

      variable = next.Dummy;
      return true;
    }

    public override Expr VisitLambdaExpr(LambdaExpr node)
    {
      var attributes = _lambdaAttrs == null ? null : FillAttributes(_lambdaAttrs, true);
      var body = VisitExpr(node.Body);
      return new LambdaExpr(node.tok, node.TypeParameters, node.Dummies, attributes, body);
    }

    /// <summary>
    /// Fills the attributes of a quantifier or let expression, where a literal argument is not a hole.
    /// </summary>
    public override QKeyValue VisitQKeyValue(QKeyValue node)
    {
      return FillAttributes(node, false);
    }

    private QKeyValue FillAttributes(QKeyValue node, bool literalsAreHoles)
    {
      var arguments = node.Params
        .Select(p => p is Expr e && (literalsAreHoles || e is not LiteralExpr) ? Visit(e) : p).ToList();
      node.ClearParams();
      node.AddParams(arguments);
      if (node.Next != null)
      {
        node.Next = FillAttributes(node.Next, literalsAreHoles);
      }

      return node;
    }

    public override Expr VisitExistsExpr(ExistsExpr node)
    {
      if (GetReplacementVariable(node, out var variable))
      {
        return new IdentifierExpr(variable.tok, variable);
      }

      return base.VisitExistsExpr(node);
    }

    public override Expr VisitForallExpr(ForallExpr node)
    {
      if (GetReplacementVariable(node, out var variable))
      {
        return new IdentifierExpr(variable.tok, variable);
      }

      return base.VisitForallExpr(node);
    }

    public override Expr VisitIdentifierExpr(IdentifierExpr node)
    {
      if (GetReplacementVariable(node, out var variable))
      {
        return new IdentifierExpr(variable.tok, variable);
      }

      return base.VisitIdentifierExpr(node);
    }

    public override Expr VisitLetExpr(LetExpr node)
    {
      if (GetReplacementVariable(node, out var variable))
      {
        return new IdentifierExpr(variable.tok, variable);
      }

      return base.VisitLetExpr(node);
    }

    public override Expr VisitLiteralExpr(LiteralExpr node)
    {
      if (GetReplacementVariable(node, out var variable))
      {
        return new IdentifierExpr(variable.tok, variable);
      }

      return base.VisitLiteralExpr(node);
    }

    public override Expr VisitNAryExpr(NAryExpr node)
    {
      if (GetReplacementVariable(node, out var variable))
      {
        return new IdentifierExpr(variable.tok, variable);
      }

      return base.VisitNAryExpr(node);
    }

    public override Expr VisitOldExpr(OldExpr node)
    {
      if (GetReplacementVariable(node, out var variable))
      {
        return new IdentifierExpr(variable.tok, variable);
      }

      return base.VisitOldExpr(node);
    }
  }
}