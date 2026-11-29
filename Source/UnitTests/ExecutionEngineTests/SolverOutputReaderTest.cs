using System.Collections.Generic;
using System.IO;
using Microsoft.Boogie.SMTLib;
using NUnit.Framework;

namespace ExecutionEngineTests;

[TestFixture]
public class SolverOutputReaderTest {
  /// <summary>
  /// Ending the parser's input is the only thing that wakes a read already waiting for a line, so a reader that
  /// stops without doing so leaves every later read waiting for one forever, which no time limit cuts short.
  /// Handling a line can fail: at verbosity the solver's reader writes each line it reads to the console.
  /// </summary>
  [Test]
  public void AReaderWhoseHandlerThrowsStillEndsTheInput() {
    var ended = false;
    var handled = new List<string>();

    Assert.Throws<IOException>(() => SMTLibProcess.ReadLinesUntilTheEnd(
      new StringReader("first\nsecond\n"),
      line => {
        handled.Add(line);
        throw new IOException("the console is gone");
      },
      () => ended = true));

    Assert.IsTrue(ended, "the input was not ended");
    Assert.AreEqual(new[] { "first" }, handled, "the reader read on after the failure");
  }

  /// <summary>
  /// The ordinary end, for contrast: every line is handled, and the input ends once.
  /// </summary>
  [Test]
  public void AReaderThatReachesTheEndEndsTheInputOnce() {
    var ends = 0;
    var handled = new List<string>();

    SMTLibProcess.ReadLinesUntilTheEnd(new StringReader("first\nsecond\n"), handled.Add, () => ends++);

    Assert.AreEqual(new[] { "first", "second" }, handled);
    Assert.AreEqual(1, ends);
  }
}
