using System;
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
  public async Task CheckerGivenBackToADisposedPoolIsClosed() {
    var solver = new ClosableSolver();
    var pool = CreatePool(() => solver);
    var checker = await pool.FindCheckerFor(null, null, CancellationToken.None);
    pool.Dispose();
    await checker.GoBackToIdle();
    Assert.IsTrue(solver.Closed);
  }

  // How a cancelled check, or GoBackToIdle when the solver misses its ping, gives back a checker it closes.
  [Test]
  public async Task CheckerClosedAfterThePoolIsDisposedGivesBackItsSlot() {
    var pool = CreatePool(() => new NoopSolver());
    var checker = await pool.FindCheckerFor(null, null, CancellationToken.None);
    pool.Dispose();
    checker.Close();
    Assert.DoesNotThrow(pool.ReleaseCheckerPoolSemaphore);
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

  private class ClosableSolver : NoopSolver {
    public bool Closed { get; private set; }
    public override void Close() => Closed = true;
  }
}