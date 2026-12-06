// RUN: %parallel-boogie "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

procedure Impure();

pure procedure HasOutput() returns (x: int);

procedure Main();

implementation Main()
{
  call forall Impure;
  call forall HasOutput;
}
