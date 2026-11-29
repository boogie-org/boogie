// A prover that cannot be found ends Houdini in a fatal error.
// RUN: ! %boogie /contractInfer /proverOpt:PROVER_PATH=bogus-path "%s" > "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK-L: Fatal Error: ProverException: Cannot find specified prover: bogus-path

const {:existential true} b: bool;

procedure P(x: int)
  requires b ==> x > 0;
{
}
