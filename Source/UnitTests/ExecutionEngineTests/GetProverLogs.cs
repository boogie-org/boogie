using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Threading.Tasks;
using Microsoft.Boogie;
using NUnit.Framework;

namespace ExecutionEngineTests;

public static class GetProverLogs
{
  public static async Task<string> GetProverLogForProgram(ExecutionEngineOptions options, string procedure,
    Func<ExecutionEngine, Program, Task> verify = null)
  {
    var logs = await GetProverLogsForProgram(options, procedure, verify).ToListAsync();
    Assert.AreEqual(1, logs.Count);
    return logs[0];
  }
    
  public static async IAsyncEnumerable<string> GetProverLogsForProgram(ExecutionEngineOptions options, string procedure1,
    Func<ExecutionEngine, Program, Task> verify = null)
  {
    string directory = Path.Combine(Path.GetTempPath(), Path.GetRandomFileName());
    using (var engine = ExecutionEngine.CreateWithoutSharedCache(options)) {
      var defines = new List<string>() { "FILE_0" };

      // Parse error are printed to StdOut :/
      int errorCount = Parser.Parse(new StringReader(procedure1), "1", defines, out Program program1,
        engine.Options.UseBaseNameForFileName);
      Assert.AreEqual(0, errorCount);
      Directory.CreateDirectory(directory);
      var temp1 = directory + "/proverLog";
      engine.Options.ProverLogFilePath = temp1;
      engine.Options.ProverOptions.Add("SOLVER=noop");
      verify ??= (e, p) => e.ProcessProgram(Console.Out, p, "1");
      await verify(engine, program1);
    }
    foreach (var proverFile in Directory.GetFiles(directory)) {
      yield return await File.ReadAllTextAsync(proverFile);
    }
  }
}