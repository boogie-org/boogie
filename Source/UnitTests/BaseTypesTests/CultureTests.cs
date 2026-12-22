using Microsoft.BaseTypes;
using NUnit.Framework;

namespace BaseTypesTests
{
  // Under ar, "-" is no sign.
  [TestFixture, SetCulture("ar")]
  public class CultureTests
  {
    [TestCase("-15e-1")]
    public void BigDecRoundTrips(string text)
    {
      Assert.AreEqual(text, BigDec.FromString(text).ToString());
    }

    [TestCase("-5")]
    public void BigNumRoundTrips(string text)
    {
      Assert.AreEqual(text, BigNum.FromString(text).ToString());
    }

    [TestCase("0x1.8e-1f24e8")]
    [TestCase("0x2.0e-1f2e8")]
    public void BigFloatRoundTrips(string text)
    {
      Assert.AreEqual(text, BigFloat.FromString(text).ToString());
    }
  }
}
