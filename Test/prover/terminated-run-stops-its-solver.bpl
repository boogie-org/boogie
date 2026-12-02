// RUN: %S/signal-when-busy.sh TERM %t.pid %boogie /proverOpt:PROVER_PATH=busy-solver.sh "%s"
// RUN: %S/signal-when-busy.sh HUP %t.pid %boogie /proverOpt:PROVER_PATH=busy-solver.sh "%s"

procedure P(x: int) {
  assert x > 0;
}
