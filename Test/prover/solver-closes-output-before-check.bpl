// A solver that closes its output but goes on reading is reported as having closed it.
// RUN: %boogie /proverOpt:PROVER_PATH=closes-output-at-first-ping.sh "%s" | %OutputCheck "%s"
// CHECK-L: Advisory: P SKIPPED: Prover closed its output.

// Batch mode sends no ping, so the solver never closes its output.
// UNSUPPORTED: batch_mode

procedure P(x: int) {
  assert x == x;
}
