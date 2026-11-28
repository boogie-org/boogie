// A cancelled check stops waiting for a solver that has gone silent, with no time limit to end the wait: at the ping
// after (reset), at the ping after the VC, or at (check-sat).
// RUN: ! env PINGS=0 %boogie -timeLimit:0 -processTimeLimit:2 /proverOpt:PROVER_PATH=answers-first-pings.sh "%s" > "%t"
// RUN: ! env PINGS=1 %boogie -timeLimit:0 -processTimeLimit:2 /proverOpt:PROVER_PATH=answers-first-pings.sh "%s" >> "%t"
// RUN: ! env PINGS=2 %boogie -timeLimit:0 -processTimeLimit:2 /proverOpt:PROVER_PATH=answers-first-pings.sh "%s" >> "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-NOT: Fatal Error

procedure P(x: int) {
  assert x == x;
}
