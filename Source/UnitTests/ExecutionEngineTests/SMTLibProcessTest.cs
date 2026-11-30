using System;
using System.Collections.Concurrent;
using System.IO;
using System.Threading;
using Microsoft.Boogie;
using Microsoft.Boogie.SMTLib;
using NUnit.Framework;

namespace ExecutionEngineTests;

[TestFixture]
public class SMTLibProcessTest {
  /// <summary>
  /// The solver complains at once, and the error reader has read the line well before the handler subscribes.
  /// </summary>
  [Test]
  public void TheHandlerHearsWhatTheSolverSaidBeforeItSubscribed() {
    if (OperatingSystem.IsWindows()) {
      Assert.Ignore("needs a shell script for a solver");
    }

    var solverPath = Path.GetTempFileName();
    var written = solverPath + ".written";
    File.WriteAllText(solverPath, $"""
      echo "unknown option" >&2
      touch '{written}'
      cat > /dev/null
      """.ReplaceLineEndings("\n"));
    var libOptions = CommandLineOptions.FromArguments(TextWriter.Null);
    var solver = new SMTLibProcess(libOptions,
      new SMTLibSolverOptions(libOptions) { ProverPath = "/bin/bash", SolverArguments = { solverPath } });
    try {
      var timeout = TimeSpan.FromSeconds(10);
      Assert.IsTrue(SpinWait.SpinUntil(() => File.Exists(written), timeout));
      Thread.Sleep(100);
      var errors = new ConcurrentQueue<string>();
      solver.AddErrorHandler(errors.Enqueue);
      Assert.IsTrue(SpinWait.SpinUntil(() => !errors.IsEmpty, timeout), "the handler heard nothing");
      Assert.AreEqual(new[] { "unknown option" }, errors.ToArray());
    } finally {
      solver.Close();
      File.Delete(solverPath);
      File.Delete(written);
    }
  }
}
