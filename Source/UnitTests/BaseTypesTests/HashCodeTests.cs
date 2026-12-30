using System.Numerics;
using Microsoft.BaseTypes;
using NUnit.Framework;

namespace BaseTypesTests
{
  /// <summary>
  /// These hash codes must be the same in every process. Comparing them with constants checks that; comparing two
  /// computed in one process would not.
  /// </summary>
  [TestFixture]
  public class HashCodeTests
  {
    // The values that fit in an int, except int.MinValue, hash to themselves, as BigInteger's do; the others hash as
    // BigInteger's did up to .NET 6.
    [TestCase("-5", -5)]
    [TestCase("2147483647", 2147483647)]
    [TestCase("-2147483648", 2147483647)]
    [TestCase("2147483648", -2147483520)]
    [TestCase("18446744073709551615", 16384)]
    [TestCase("18446744073709551616", 2113536)]
    public void BigNumHashCodeIsTheSameInEveryProcess(string value, int hashCode)
    {
      Assert.AreEqual(hashCode, BigNum.FromString(value).GetHashCode());
    }

    [Test]
    public void BigDecHashCodeIsTheSameInEveryProcess()
    {
      Assert.AreEqual(27475968, BigDec.FromString("18446744073709551616").GetHashCode());
    }

    [Test]
    public void BigFloatHashCodeIsTheSameInEveryProcess()
    {
      // A significand and an exponent that do not fit in an int
      var value = new BigFloat(true, BigInteger.One << 111, (BigInteger.One << 39) - 1, 113, 40);
      Assert.AreEqual(-689191735, value.GetHashCode());
    }

    [Test]
    public void RoundingModeHashCodeIsTheSameInEveryProcess()
    {
      Assert.AreEqual(223859529, RoundingMode.RNE.GetHashCode());
    }
  }
}
