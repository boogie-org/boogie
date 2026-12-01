#nullable enable
using System;
using System.Collections.Concurrent;
using System.Threading;
using System.Threading.Tasks;
using Microsoft.Boogie;

namespace VC
{
  public class CheckerPool
  {
    private readonly ConcurrentStack<Checker> availableCheckers = new();
    private readonly SemaphoreSlim checkerPoolSemaphore;
    private bool disposed;
    private int numCreatedCheckers;

    private bool Disposed
    {
      get
      {
        lock (this) {
          return disposed;
        }
      }
      set
      {
        lock (this) {
          disposed = value;
        }
      }
    }

    public VCGenOptions Options { get; }

    public CheckerPool(VCGenOptions options)
    {
      Options = options;
      checkerPoolSemaphore = new(options.VcsCores);
    }

    public async Task<Checker> FindCheckerFor(Program program, Split? split, CancellationToken cancellationToken)
    {
      await checkerPoolSemaphore.WaitAsync(cancellationToken);
      try {
        cancellationToken.ThrowIfCancellationRequested();
        ObjectDisposedException.ThrowIf(Disposed, this);
        if (!availableCheckers.TryPop(out var checker)) {
          checker = CreateNewChecker();
        }
        checker.Prepare(program, split);
        return checker;
      } catch (Exception) {
        ReleaseCheckerPoolSemaphore();
        throw;
      }
    }

    private Checker CreateNewChecker()
    {
      var log = Options.ProverLogFilePath;
      var index = Interlocked.Increment(ref numCreatedCheckers) - 1;
      if (log != null && !log.Contains("@PROC@") && index > 0) {
        log = log + "." + index;
      }
      return new Checker(this, log, Options.ProverLogFileAppend);
    }

    public void Dispose()
    {
      Disposed = true;
      Drain();
    }

    public void AddChecker(Checker checker)
    {
      if (checker.IsClosed) {
        throw new Exception();
      }
      availableCheckers.Push(checker);
      ReleaseCheckerPoolSemaphore();
    }

    public void ReleaseCheckerPoolSemaphore()
    {
      checkerPoolSemaphore.Release();
      Drain();
    }

    // This method closes the checkers in the pool.
    // It is called whenever an operation releases checkerPoolSemaphore.
    private void Drain()
    {
      if (!Disposed)
      {
        return;
      }
      while (availableCheckers.TryPop(out var checker)) {
        checker.Close();
      }
    }
  }
}