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
  private static readonly TimeSpan Timeout = TimeSpan.FromSeconds(10);
  private string solverPath;

  [SetUp]
  public void SetUp() {
    if (OperatingSystem.IsWindows()) {
      Assert.Ignore("needs a shell script for a solver");
    }

    solverPath = Path.GetTempFileName();
  }

  [TearDown]
  public void TearDown() {
    File.Delete(solverPath);
  }

  /// <summary>
  /// The solver complains at once, and the error reader has read the line well before the handler subscribes.
  /// </summary>
  [Test]
  public void TheHandlerHearsWhatTheSolverSaidBeforeItSubscribed() {
    var written = solverPath + ".written";
    var solver = StartSolver($"""
      echo "unknown option" >&2
      touch '{written}'
      cat > /dev/null
      """);
    try {
      Assert.IsTrue(SpinWait.SpinUntil(() => File.Exists(written), Timeout));
      Thread.Sleep(100);
      var errors = new ConcurrentQueue<string>();
      solver.AddErrorHandler(errors.Enqueue);
      Assert.IsTrue(SpinWait.SpinUntil(() => !errors.IsEmpty, Timeout), "the handler heard nothing");
      Assert.AreEqual(new[] { "unknown option" }, errors.ToArray());
    } finally {
      solver.Close();
      File.Delete(written);
    }
  }

  /// <summary>
  /// The handler is still busy with the solver's complaint when the error reply and the answer arrive on its output.
  /// </summary>
  [Test]
  public void AnAnswerDoesNotWaitForTheErrorHandler() {
    var solver = StartSolver("""
      while read -r line; do
        case "$line" in
          "(get-info :name)") echo '(:name "mock")' ;;
          *) echo complaint >&2; sleep 0.1; echo '(error "unknown command")'; echo '(answer)' ;;
        esac
      done
      """);
    var release = new ManualResetEventSlim();
    solver.AddErrorHandler(line => {
      if (line == "complaint") {
        release.Wait();
      }
    });
    try {
      var answer = solver.SendRequest("(request)");
      Assert.IsTrue(answer.Wait(Timeout), "the answer waited for the handler");
      Assert.AreEqual("answer", answer.Result.Name);
    } finally {
      release.Set();
      solver.Close();
    }
  }

  private SMTLibProcess StartSolver(string script) {
    File.WriteAllText(solverPath, script.ReplaceLineEndings("\n"));
    var libOptions = CommandLineOptions.FromArguments(TextWriter.Null);
    return new SMTLibProcess(libOptions,
      new SMTLibSolverOptions(libOptions) { ProverPath = "/bin/bash", SolverArguments = { solverPath } });
  }
}
