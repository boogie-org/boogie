using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Boogie;

public class ForallCallCmd : CallCommonality
{
  private sealed class GeneratedExpressionVisitor : StandardVisitor
  {
    public override Expr VisitNAryExpr(NAryExpr node)
    {
      node.TypeParameters ??= SimpleTypeParamInstantiation.EMPTY;
      return base.VisitNAryExpr(node);
    }
  }

  public string Callee { get; }
  public Procedure Proc { get; private set; }

  public ForallCallCmd(IToken tok, string callee, QKeyValue attributes)
    : base(tok, attributes)
  {
    Callee = callee;
  }

  public override void Resolve(ResolutionContext rc)
  {
    (this as ICarriesAttributes).ResolveAttributes(rc);
    Proc = rc.LookUpProcedure(Callee);
    if (Proc == null)
    {
      rc.Error(this, "call to undeclared procedure: {0}", Callee);
      return;
    }

    if (Proc.GetType() != typeof(Procedure) || !Proc.IsPure)
    {
      rc.Error(this, "forall call target must be a pure procedure");
    }

    if (Proc.OutParams.Count > 0)
    {
      rc.Error(this, "forall call target cannot have output parameters");
    }

    var id = QKeyValue.FindStringAttribute(Attributes, "id");
    if (id != null)
    {
      rc.AddStatementId(tok, id);
    }
  }

  public override void Typecheck(TypecheckingContext tc)
  {
    (this as ICarriesAttributes).TypecheckAttributes(tc);
    if (Proc != null)
    {
      ((AssumeCmd)GetDesugaring(PrintOptions.Default)).Expr.Typecheck(tc);
    }
  }

  public override void AddAssignedIdentifiers(List<IdentifierExpr> vars)
  {
  }

  public override void Emit(TokenTextWriter stream, int level)
  {
    stream.Write(this, level, "call ");
    stream.Write("forall ");
    EmitAttributes(stream, Attributes);
    stream.Write(TokenTextWriter.SanitizeIdentifier(Callee));
    stream.WriteLine(";");
    base.Emit(stream, level);
  }

  protected override Cmd ComputeDesugaring(PrintOptions options)
  {
    var boundVariables = new List<Variable>();
    var variableSubstitution = new Dictionary<Variable, Expr>();
    foreach (var formal in Proc.InParams)
    {
      var boundVariable = new BoundVariable(formal.tok,
        new TypedIdent(formal.tok, formal.Name, formal.TypedIdent.Type));
      boundVariables.Add(boundVariable);
      variableSubstitution.Add(formal, Expr.Ident(boundVariable));
    }

    var substitution = Substituter.SubstitutionFromDictionary(variableSubstitution);
    var preconditions = Proc.InParams
      .Where(formal => formal.TypedIdent.WhereExpr != null)
      .Select(formal => Substituter.Apply(substitution, formal.TypedIdent.WhereExpr))
      .Concat(Proc.Requires.Select(requires =>
        Substituter.ApplyReplacingOldExprs(substitution, substitution, requires.Condition)));
    var postconditions = Proc.Ensures.Select(ensures =>
      Substituter.ApplyReplacingOldExprs(substitution, substitution, ensures.Condition));

    Expr body = Expr.Imp(Expr.And(preconditions), Expr.And(postconditions));
    new GeneratedExpressionVisitor().VisitExpr(body);
    if (Proc.TypeParameters.Count > 0 || boundVariables.Count > 0)
    {
      var forall = new ForallExpr(tok, new List<TypeVariable>(Proc.TypeParameters), boundVariables, body)
      {
        Type = Type.Bool
      };
      body = forall;
    }

    var attributes = Attributes == null ? null : (QKeyValue)Attributes.Clone();
    return new AssumeCmd(tok, body, attributes);
  }

  public override Absy StdDispatch(StandardVisitor visitor)
  {
    return visitor.VisitForallCallCmd(this);
  }
}
