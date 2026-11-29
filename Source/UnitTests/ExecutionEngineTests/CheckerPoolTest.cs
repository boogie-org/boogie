using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.IO;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;
using Microsoft.Boogie.SMTLib;
using NUnit.Framework;
using VC;

namespace ExecutionEngineTests;

[TestFixture]
public class CheckerPoolTest {
  [Test]
  public async Task CheckerOfADisposedPoolIsClosedWhenItsSolverDoesNotAnswer() {
    var solver = new UnresponsiveSolver();
    var pool = CreatePool(() => solver);
    var checker = await pool.FindCheckerFor(null, null, CancellationToken.None);
    pool.Dispose();
    await checker.GoBackToIdle();
    Assert.IsTrue(solver.Closed);
  }

  [Test]
  public async Task FindCheckerForFailsOnceThePoolIsDisposed() {
    var pool = CreatePool(() => new NoopSolver());
    await pool.FindCheckerFor(null, null, CancellationToken.None);
    var waiting = pool.FindCheckerFor(null, null, CancellationToken.None);
    pool.Dispose();
    Assert.ThrowsAsync<ObjectDisposedException>(() => waiting.WaitAsync(TimeSpan.FromSeconds(5)));
    Assert.ThrowsAsync<ObjectDisposedException>(() =>
      pool.FindCheckerFor(null, null, CancellationToken.None).WaitAsync(TimeSpan.FromSeconds(5)));
  }

  [Test]
  public async Task FindCheckerForResumingAfterDisposeThrowsInsteadOfCreatingAChecker() {
    var solvers = 0;
    var pool = CreatePool(() => {
      solvers++;
      return new NoopSolver();
    });
    var checker = await pool.FindCheckerFor(null, null, CancellationToken.None);
    var scheduler = new ManualScheduler();
    var waiting = Task.Factory.StartNew(() => pool.FindCheckerFor(null, null, CancellationToken.None),
      CancellationToken.None, TaskCreationOptions.None, scheduler).Unwrap();
    scheduler.RunPending();
    await checker.GoBackToIdle();
    pool.Dispose();
    for (var i = 0; i < 500 && !waiting.IsCompleted; i++) {
      scheduler.RunPending();
      await Task.Delay(10);
    }
    Assert.ThrowsAsync<ObjectDisposedException>(() => waiting.WaitAsync(TimeSpan.FromSeconds(1)));
    Assert.AreEqual(1, solvers);
  }

  [Test]
  public async Task FindCheckerForCancelledJustBeforeDisposeThrowsOperationCanceled() {
    var pool = CreatePool(() => new NoopSolver());
    await pool.FindCheckerFor(null, null, CancellationToken.None);
    var cancellation = new CancellationTokenSource();
    var waiting = pool.FindCheckerFor(null, null, cancellation.Token);
    cancellation.Cancel();
    pool.Dispose();
    Assert.CatchAsync<OperationCanceledException>(() => waiting.WaitAsync(TimeSpan.FromSeconds(5)));
  }

  private static CheckerPool CreatePool(Func<SMTLibSolver> createSolver) {
    var options = CommandLineOptions.FromArguments(TextWriter.Null);
    options.VcsCores = 1;
    options.CreateSolver = (_, _) => createSolver();
    return new CheckerPool(options);
  }

  private class UnresponsiveSolver : NoopSolver {
    public bool Closed { get; private set; }
    public override Task PingPong() => new TaskCompletionSource().Task;
    public override void Close() => Closed = true;
  }

  private class ManualScheduler : TaskScheduler {
    private readonly ConcurrentQueue<Task> tasks = new();
    protected override void QueueTask(Task task) => tasks.Enqueue(task);
    protected override bool TryExecuteTaskInline(Task task, bool taskWasPreviouslyQueued) => false;
    protected override IEnumerable<Task> GetScheduledTasks() => tasks;

    public void RunPending() {
      while (tasks.TryDequeue(out var task)) {
        TryExecuteTask(task);
      }
    }
  }
}
