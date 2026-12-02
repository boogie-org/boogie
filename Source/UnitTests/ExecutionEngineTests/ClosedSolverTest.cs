using System;
using System.IO;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Boogie.SMTLib;
using NUnit.Framework;

namespace ExecutionEngineTests;

[TestFixture]
public class ClosedSolverTest {
  private static readonly CommandLineOptions Options = CommandLineOptions.FromArguments(TextWriter.Null);

  private static void AssertFailsAsIfTheSolverDied(Task request) {
    var e = Assert.Catch(() => request.WaitAsync(TimeSpan.FromSeconds(10)).GetAwaiter().GetResult());
    Assert.That(e, Is.TypeOf<IOException>().Or.TypeOf<ProverDiedException>());
  }

  [Test]
  public void RequestsDuringCloseFailAsIfTheSolverDied() {
    var z3 = new SMTLibSolverOptions(Options);
    z3.Parse([]);
    for (var i = 0; i < 20; i++) {
      var solver = new SMTLibProcess(Options, z3);
      var requests = Task.Run(async () => {
        while (true) {
          await solver.SendRequest("(check-sat)");
        }
      });
      solver.Close();
      AssertFailsAsIfTheSolverDied(requests);
    }
  }

  [Test]
  public void CloseDuringABlockedWriteEndsTheWrite() {
    if (OperatingSystem.IsWindows()) {
      Assert.Ignore("The solver is /bin/sleep.");
    }

    // The solver never reads, so a long enough write blocks.
    var sleep = new SMTLibSolverOptions(Options) { ProverPath = "/bin/sleep", SolverArguments = { "60" } };
    var solver = new SMTLibProcess(Options, sleep);
    var write = Task.Run(() => solver.Send(new string('x', 1 << 20)));
    Thread.Sleep(500);
    Assert.That(Task.Run(solver.Close).Wait(TimeSpan.FromSeconds(5)), "Close waited for the blocked write.");
    AssertFailsAsIfTheSolverDied(write);
  }

  [Test]
  public void CloseDuringABlockedWriteEndsTheInputOfTheSolversChildren() {
    if (OperatingSystem.IsWindows()) {
      Assert.Ignore("The solver is /bin/sh.");
    }

    // sh waits to run true, so killing it leaves the subshell running, which starts reading a second later.
    var wrapper = new SMTLibSolverOptions(Options) {
      ProverPath = "/bin/sh", SolverArguments = { "-c", "\"(sleep 1; cat > /dev/null; echo end >&2); true\"" }
    };
    var solver = new SMTLibProcess(Options, wrapper);
    var inputEnded = new ManualResetEventSlim();
    solver.AddErrorHandler(line => {
      if (line == "end") {
        inputEnded.Set();
      }
    });
    _ = Task.Run(() => solver.Send(new string('x', 1 << 20)));
    Thread.Sleep(500);
    solver.Close();
    Assert.That(inputEnded.Wait(TimeSpan.FromSeconds(10)), "The input stayed open.");
  }
}
