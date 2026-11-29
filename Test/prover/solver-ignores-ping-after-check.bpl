// A solver that ignores the ping after a check is replaced for the next one.
// RUN: %boogie /proverOpt:PROVER_PATH=ignores-ping-after-check.sh "%s" | %OutputCheck "%s"
// CHECK-L: Boogie program verifier finished with 2 verified, 0 errors

// Batch mode sends no ping after a check.
// UNSUPPORTED: batch_mode

procedure P() {
  assert true;
}

procedure Q() {
  assert true;
}
