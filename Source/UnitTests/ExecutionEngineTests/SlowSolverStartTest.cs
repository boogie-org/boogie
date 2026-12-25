using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Reactive.Linq;
using System.Reactive.Threading.Tasks;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Boogie.SMTLib;
using Microsoft.Boogie.VCExprAST;
using NUnit.Framework;
using VC;

namespace ExecutionEngineTests;

/// <summary>
/// The solvers answer "unsat" to every check, so a check that starts after its timeout would verify.
/// </summary>
[TestFixture]
public class SlowSolverStartTest {
  private static readonly TimeSpan SafetyTimeout = TimeSpan.FromSeconds(60);

  private sealed class SlowSolver : UnsatSolver {
    public readonly TaskCompletionSource Answer = new(TaskCreationOptions.RunContinuationsAsynchronously);
    public volatile bool Hold;
    public volatile bool Closed;
    public volatile int Checks;

    public override Task PingPong() => Hold ? Answer.Task : Task.CompletedTask;
    public override void Close() => Closed = true;

    public override void Send(string request) {
      if (request == "(get-info :rlimit)") {
        responses.Enqueue(new SExpr(":rlimit", new SExpr("123")));
        return;
      }
      if (request == "(check-sat)") {
        Checks++;
      }
      base.Send(request);
    }
  }

  private sealed class Handler(SMTLibOptions options) : ProverInterface.ErrorHandler(options) {
  }

  private readonly List<SlowSolver> solvers = new();
  private CommandLineOptions options;
  private CheckerPool pool;

  [SetUp]
  public void SetUp() {
    solvers.Clear();
    options = CommandLineOptions.FromArguments(TextWriter.Null, "/timeLimit:1", "/vcsCores:1");
    options.CreateSolver = (_, _) => {
      var solver = new SlowSolver();
      solvers.Add(solver);
      return solver;
    };
    pool = new CheckerPool(options);
  }

  [TearDown]
  public void TearDown() => pool.Dispose();

  private Task<Checker> FindChecker() => pool.FindCheckerFor(null, null, CancellationToken.None).WaitAsync(SafetyTimeout);

  private Task Begin(Checker checker) =>
    checker.BeginCheck("slow", VCExpressionGenerator.True, new Handler(options), 1, 0, CancellationToken.None);

  private async Task<Checker> AssertACheckVerifies() {
    var checker = await FindChecker();
    await checker.WaitForStart(Begin(checker), 1, CancellationToken.None);
    await checker.ProverTask.WaitAsync(SafetyTimeout);
    Assert.AreEqual(SolverOutcome.Valid, checker.ReadOutcome());
    Assert.AreEqual(123, checker.GetProverResourceCount());
    await checker.GoBackToIdle();
    return checker;
  }

  private static void AssertTimedOut(Checker checker) {
    Assert.IsTrue(checker.ProverTask.IsCompletedSuccessfully);
    Assert.AreEqual(0, checker.GetProverResourceCount());
    Assert.AreEqual(SolverOutcome.TimeOut, checker.ReadOutcome());
    Assert.IsTrue(checker.IsClosed);
  }

  [Test]
  public async Task CheckThatTheSolverIsSlowToAcceptTimesOutAndNeverStarts() {
    var checker = await AssertACheckVerifies();
    Assert.AreSame(checker, await FindChecker());
    solvers[0].Hold = true;
    var start = Begin(checker);
    await checker.WaitForStart(start, 1, CancellationToken.None);
    AssertTimedOut(checker);
    var proverTask = checker.ProverTask;
    Assert.IsTrue(solvers[0].Closed);
    await checker.GoBackToIdle();

    // The slot is free again while the first solver still doesn't answer, and gets another checker.
    Assert.AreNotSame(checker, await AssertACheckVerifies());
    solvers[0].Answer.SetResult();
    await start.WaitAsync(SafetyTimeout);
    Assert.AreEqual(1, solvers[0].Checks);
    Assert.AreSame(proverTask, checker.ProverTask);
    AssertTimedOut(checker);
    Assert.AreEqual(2, solvers.Count);
  }

  [Test]
  public async Task ResetOfAClosedCheckerDoesNotStartASolver() {
    var checker = await FindChecker();
    solvers[0].Hold = true;
    var start = Begin(checker);
    await checker.WaitForStart(start, 1, CancellationToken.None);
    await checker.GoBackToIdle();
    solvers[0].Answer.SetException(new ProverDiedException());
    Assert.CatchAsync<ProverDiedException>(() => start.WaitAsync(SafetyTimeout));
    Assert.AreEqual(1, solvers.Count);
  }

  [Test]
  public async Task CheckWhoseVcTakesTooLongToGenerateTimesOutAndNeverStarts() {
    var checker = await FindChecker();
    var generated = new TaskCompletionSource();
    async Task GenerateAndBegin() {
      await generated.Task;
      await Begin(checker);
    }
    var start = GenerateAndBegin();
    await checker.WaitForStart(start, 1, CancellationToken.None);
    AssertTimedOut(checker);
    await checker.GoBackToIdle();
    generated.SetResult();
    await start.WaitAsync(SafetyTimeout);
    Assert.IsTrue(checker.IsClosed);
    Assert.AreEqual(0, solvers[0].Checks);
  }

  // How a cancelled check gives back its checker.
  [Test]
  public async Task CheckOfACheckerClosedBeforeItStartsNeverStarts() {
    var checker = await FindChecker();
    solvers[0].Hold = true;
    var start = Begin(checker);
    var cancellation = new CancellationTokenSource();
    var waiting = checker.WaitForStart(start, 1, cancellation.Token);
    cancellation.Cancel();
    Assert.CatchAsync<OperationCanceledException>(() => waiting);
    checker.Close();
    pool.ReleaseCheckerPoolSemaphore();
    solvers[0].Answer.SetResult();
    await start.WaitAsync(SafetyTimeout);
    Assert.AreEqual(0, solvers[0].Checks);
    Assert.IsNull(checker.ProverTask);
  }

  [Test]
  public async Task CheckThatStartedInTimeIsNotGivenUpOn() {
    var checker = await FindChecker();
    var returned = new TaskCompletionSource();
    async Task BeginAndLinger() {
      await Begin(checker);
      await returned.Task;
    }
    var waiting = checker.WaitForStart(BeginAndLinger(), 1, CancellationToken.None);
    await Task.Delay(TimeSpan.FromSeconds(1.5));
    Assert.IsFalse(waiting.IsCompleted);
    returned.SetResult();
    await waiting.WaitAsync(SafetyTimeout);
    await checker.ProverTask.WaitAsync(SafetyTimeout);
    Assert.AreEqual(SolverOutcome.Valid, checker.ReadOutcome());
    await checker.GoBackToIdle();
  }

  // A TimeoutException of the start itself is what WaitForStart sees if the start fails just as its time runs out.
  [Test]
  public async Task FailureToStartIsNotATimeout() {
    var checker = await FindChecker();
    var start = Task.FromException(new TimeoutException());
    Assert.ThrowsAsync<TimeoutException>(() => checker.WaitForStart(start, 1, CancellationToken.None));
    Assert.IsFalse(checker.IsClosed);
  }

  // P has two assertions, since VerifyImplementation reports the timeout of a check with one assertion as an error.
  private Program ParseProgram() {
    solvers.Clear();
    options.CreateSolver = (_, _) => {
      var solver = new SlowSolver { Hold = solvers.Count == 0 };
      solvers.Add(solver);
      return solver;
    };
    Assert.AreEqual(0, Parser.Parse(@"
procedure P(x: int) { assert x == x; assert x < x + 1; }
procedure Q(x: int) { assert x + 1 > x; }
", "slow.bpl", out var program));
    return program;
  }

  [Test]
  public async Task VerificationTaskTimesOutAndTheNextOneVerifies() {
    var program = ParseProgram();
    using var engine = ExecutionEngine.CreateWithoutSharedCache(options);
    var tasks = await engine.GetVerificationTasks(program);
    Assert.AreEqual(2, tasks.Count);
    var outcomes = new List<SolverOutcome>();
    foreach (var task in tasks) {
      var completed = await task.TryRun()!.OfType<Completed>().FirstAsync().ToTask().WaitAsync(SafetyTimeout);
      outcomes.Add(completed.Result.Outcome);
    }
    Assert.AreEqual(new[] { SolverOutcome.TimeOut, SolverOutcome.Valid }, outcomes);
    Assert.AreEqual(0, solvers[0].Checks);
  }

  [Test]
  public async Task VerifyImplementationTimesOutAndTheNextOneVerifies() {
    var program = ParseProgram();
    Assert.AreEqual(0, program.Resolve(options));
    Assert.AreEqual(0, program.Typecheck(options));
    var generator = new VerificationConditionGenerator(program, pool);
    var outcomes = new List<VcOutcome>();
    foreach (var implementation in program.Implementations.ToList()) {
      outcomes.Add(await generator.VerifyImplementation(new ImplementationRun(implementation, TextWriter.Null),
        new VerificationResultCollector(options), CancellationToken.None).WaitAsync(SafetyTimeout));
    }
    Assert.AreEqual(new[] { VcOutcome.TimedOut, VcOutcome.Correct }, outcomes);
    Assert.AreEqual(0, solvers[0].Checks);
  }
}
