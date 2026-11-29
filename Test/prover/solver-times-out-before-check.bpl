// A solver that runs out of its hard time limit before it answers anything gives the check a timeout.
// RUN: %boogie /proverOpt:PROVER_PATH=times-out-at-first-ping.sh "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Boogie program verifier finished with 0 verified, 1 error

// Batch mode sends no ping.
// UNSUPPORTED: batch_mode

procedure P(x: int) {
  assert x == x;
}
