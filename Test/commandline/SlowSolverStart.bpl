// In batch mode the solver starts within the check, so there is nothing to wait for.
// UNSUPPORTED: batch_mode
// The solver takes 4 s to start and the first check has 1 s, so that check times out.
// RUN: %boogie /vcsCores:1 "/proverOpt:PROVER_PATH=%S/slow-solver.sh" "%s" > "%t.slow"
// RUN: %diff "%s.slow.expect" "%t.slow"
// RUN: %boogie /vcsCores:1 "%s" > "%t.normal"
// RUN: %diff "%s.normal.expect" "%t.normal"

procedure {:timeLimit 1} Slow(x: int)
{
  assert x == x;
  assert x < x + 1;
}

procedure Wrong(x: int)
{
  assert x > 0;
}

procedure Right(x: int)
{
  assert x + 1 > x;
}
