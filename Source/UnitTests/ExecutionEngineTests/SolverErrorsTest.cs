using System;
using System.Collections.Generic;
using System.IO;
using System.Reactive.Threading.Tasks;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Boogie.SMTLib;
using NUnit.Framework;

namespace ExecutionEngineTests;

[TestFixture]
public class SolverErrorsTest
{
  private static async Task<IReadOnlyList<string>> SolverErrorsOfACheck(bool batchMode, string option)
  {
    Parser.Parse("procedure P(x: int) { assert x == x; }", "fakeFilename", out var program);
    var arguments = batchMode ? new[] { option, "/proverOpt:BATCH_MODE=true" } : new[] { option };
    var options = CommandLineOptions.FromArguments(TextWriter.Null, arguments);
    var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var task = (await engine.GetVerificationTasks(program))[0];
    try
    {
      return ((Completed)await task.TryRun()!.ToTask()).Result.SolverErrors;
    }
    catch (UnexpectedProverOutputException e)
    {
      return e.SolverErrors;
    }
  }

  [TestCase(false)]
  [TestCase(true)]
  public async Task AnErrorTheSolverReportsDuringACheckReachesTheCaller(bool batchMode)
  {
    var errors = await SolverErrorsOfACheck(batchMode, "/proverOpt:O:smt.bogus=1");
    Assert.That(errors, Has.Some.Contains("unknown parameter 'bogus'"));
  }

  [TestCase(false)]
  [TestCase(true)]
  public async Task AnErrorADeadSolverReportedReachesTheCaller(bool batchMode)
  {
    if (OperatingSystem.IsWindows())
    {
      Assert.Ignore("The solver is a shell script.");
      return;
    }

    // Ends its output before it says why it fails.
    var solver = Path.Combine(Path.GetTempPath(), Path.GetRandomFileName() + ".sh");
    await File.WriteAllTextAsync(solver, "#!/bin/sh\nexec 1>&-\necho 'fatal error: cannot continue' >&2\nexit 1\n");
    File.SetUnixFileMode(solver, UnixFileMode.UserRead | UnixFileMode.UserWrite | UnixFileMode.UserExecute);
    try
    {
      var errors = await SolverErrorsOfACheck(batchMode, "/proverOpt:PROVER_PATH=" + solver);
      Assert.That(errors, Has.Some.Contains("fatal error: cannot continue"));
    }
    finally
    {
      File.Delete(solver);
    }
  }
}
