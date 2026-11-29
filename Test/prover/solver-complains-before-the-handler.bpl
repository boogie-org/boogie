// A solver that writes to stderr before the prover has attached its handler is still heard, so its check stays
// inconclusive rather than being trusted. The reader starts with the solver, which is before that handler, so
// what it reads first has to be kept until someone is listening.
// RUN: %boogie /proverOpt:PROVER_PATH=complains-at-once.sh "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Prover error: unknown option: --nonsense
// CHECK-L: Verification inconclusive (P)

procedure P(x: int) {
  assert x == x;
}
