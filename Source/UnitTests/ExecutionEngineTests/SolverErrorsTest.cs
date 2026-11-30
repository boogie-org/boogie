using System;
using System.IO;
using System.Reactive.Threading.Tasks;
using System.Threading.Tasks;
using Microsoft.Boogie;
using NUnit.Framework;

namespace ExecutionEngineTests;

[TestFixture]
public class SolverErrorsTest
{
  private static async Task<IVerificationStatus> Verify(params string[] arguments)
  {
    Parser.Parse("procedure P(x: int) { assert x == x; }", "fakeFilename", out var program);
    var options = CommandLineOptions.FromArguments(TextWriter.Null, arguments);
    var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var task = (await engine.GetVerificationTasks(program))[0];
    return await task.TryRun()!.ToTask();
  }

  [Test]
  public async Task AnErrorOfALiveSolverReachesTheResult()
  {
    var result = ((Completed)await Verify("/proverOpt:O:smt.bogus=1")).Result;
    Assert.That(result.SolverErrors, Has.Some.Contains("unknown parameter 'bogus'"));
  }

  [Test]
  public void AnErrorOfADeadSolverReachesTheException()
  {
    if (OperatingSystem.IsWindows())
    {
      Assert.Ignore("The solver is a shell script.");
      return;
    }

    // Exits when batch mode ends its input. Its error comes later, from a job that has closed its copy of the output.
    var solver = Path.Combine(Path.GetTempPath(), Path.GetRandomFileName() + ".sh");
    File.WriteAllText(solver,
      "#!/bin/sh\ncat > /dev/null\n(exec 1>&-; sleep 0.03; echo 'fatal error: cannot continue' >&2) &\nexit 1\n");
    File.SetUnixFileMode(solver, UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute);
    try
    {
      var e = Assert.ThrowsAsync<ProverDiedException>(() =>
        Verify("/proverOpt:PROVER_PATH=" + solver, "/proverOpt:BATCH_MODE=true"));
      Assert.That(e.SolverErrors, Has.Member("fatal error: cannot continue"));
    }
    finally
    {
      File.Delete(solver);
    }
  }
}
