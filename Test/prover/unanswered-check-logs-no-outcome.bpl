// The log of a check that the solver leaves unanswered records no outcome for it.
// RUN: rm -f "%t.smt2"
// RUN: %boogie /proverOpt:PROVER_PATH=answers-only-pings.sh /proverLog:"%t.smt2" "%s" | %OutputCheck "%s"
// RUN: grep "boogie-vc-id P" "%t.smt2"
// RUN: ! grep "; Valid" "%t.smt2"
// CHECK-L: Verification inconclusive (P)

// Batch mode logs no outcome.
// UNSUPPORTED: batch_mode

procedure P(x: int) {
  assert x == x;
}
