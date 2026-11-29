using System;
using System.IO;
using System.Threading;
using Microsoft.Boogie;
using Microsoft.Boogie.SMTLib;
using NUnit.Framework;

namespace ExecutionEngineTests;

[TestFixture]
public class SMTLibProcessTest {
  /// <summary>
  /// The handler's exception fails the read that waits for the solver, and the error stream is still read: the solver
  /// writes more than a pipe holds before it creates the file.
  /// </summary>
  [Test]
  public void AnErrorHandlerThatThrowsFailsTheWaitingRead() {
    if (OperatingSystem.IsWindows()) {
      Assert.Ignore("needs a shell script for a solver");
    }

    var solverPath = Path.GetTempFileName();
    var drained = solverPath + ".drained";
    File.WriteAllText(solverPath, $"""
      read -r ping
      echo error >&2
      head -c 200000 /dev/zero | tr '\0' x | fold -w 100 >&2
      touch '{drained}'
      cat > /dev/null
      """.ReplaceLineEndings("\n"));
    var libOptions = CommandLineOptions.FromArguments(TextWriter.Null);
    var solver = new SMTLibProcess(libOptions,
      new SMTLibSolverOptions(libOptions) { ProverPath = "/bin/bash", SolverArguments = { solverPath } });
    var failure = new InvalidOperationException("the host cannot take it");
    solver.AddErrorHandler(_ => throw failure);
    try {
      var timeout = TimeSpan.FromSeconds(10);
      Assert.AreSame(failure, Assert.ThrowsAsync<InvalidOperationException>(() => solver.PingPong().WaitAsync(timeout)));
      Assert.IsTrue(SpinWait.SpinUntil(() => File.Exists(drained), timeout), "the error stream was not read");
    } finally {
      solver.Close();
      File.Delete(solverPath);
      File.Delete(drained);
    }
  }
}
