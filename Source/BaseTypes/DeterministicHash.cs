using System;
using System.Buffers.Binary;
using System.Numerics;

namespace Microsoft.BaseTypes
{
  /// <summary>
  /// Hash codes that are the same in every process, for the content hashes by which the checker orders the declarations
  /// that it sends to the solver. .NET seeds <see cref="System.HashCode"/> and the hash codes of strings randomly per
  /// process, and since .NET 7 BigInteger uses System.HashCode for a magnitude of 2^31 or more.
  /// </summary>
  public static class DeterministicHash
  {
    /// <summary>
    /// The hash code that <see cref="BigInteger.GetHashCode"/> returned up to .NET 6, which it still returns for the
    /// values that fit in an int, except int.MinValue.
    /// </summary>
    internal static int Of(BigInteger value)
    {
      if (int.MinValue < value && value <= int.MaxValue)
      {
        return (int)value;
      }

      var magnitude = BigInteger.Abs(value);
      var bytes = new byte[(magnitude.GetByteCount(isUnsigned: true) + 3) / 4 * 4];
      magnitude.TryWriteBytes(bytes, out _, isUnsigned: true);
      var hash = unchecked((uint)value.Sign);
      for (var index = bytes.Length - 4; index >= 0; index -= 4)
      {
        hash = BitOperations.RotateLeft(hash, 7) ^ BinaryPrimitives.ReadUInt32LittleEndian(bytes.AsSpan(index));
      }
      return unchecked((int)hash);
    }

    public static int Of(string str)
    {
      unchecked
      {
        int hash1 = (5381 << 16) + 5381;
        int hash2 = hash1;

        for (int i = 0; i < str.Length; i += 2)
        {
          hash1 = ((hash1 << 5) + hash1) ^ str[i];
          if (i == str.Length - 1)
          {
            break;
          }

          hash2 = ((hash2 << 5) + hash2) ^ str[i + 1];
        }

        return hash1 + (hash2 * 1566083941);
      }
    }

    internal static int Combine(params int[] hashCodes)
    {
      var hash = 0;
      foreach (var hashCode in hashCodes)
      {
        hash = unchecked(31 * hash + hashCode);
      }
      return hash;
    }
  }
}
