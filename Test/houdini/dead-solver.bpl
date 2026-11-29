// A dead solver ends Houdini in a fatal error.
// RUN: ! %boogie /contractInfer /proverOpt:PROVER_PATH=/usr/bin/false "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Fatal Error: ProverException: Prover

const {:existential true} b: bool;

procedure P(x: int)
  requires b ==> x > 0;
{
}
