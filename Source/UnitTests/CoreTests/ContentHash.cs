using Microsoft.BaseTypes;
using Microsoft.Boogie;
using NUnit.Framework;

namespace CoreTests
{
  /// <summary>
  /// Content hashes must be the same in every process. Comparing one with a constant checks that; comparing two
  /// computed in one process would not.
  /// </summary>
  [TestFixture]
  public class ContentHash
  {
    [Test]
    public void BitvectorLiteralContentHashIsTheSameInEveryProcess()
    {
      var literal = new LiteralExpr(Token.NoToken, BigNum.FromString("18446744073709551616"), 65);
      Assert.AreEqual(2113536 ^ 65, literal.ContentHash);
    }
  }
}
