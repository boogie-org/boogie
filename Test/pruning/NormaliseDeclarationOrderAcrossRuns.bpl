// RUN: %boogie /normalizeDeclarationOrder:1 /proverOpt:SOLVER=noop /proverLog:"%t.1.smt2" "%s" > "%t"
// RUN: %boogie /normalizeDeclarationOrder:1 /proverOpt:SOLVER=noop /proverLog:"%t.2.smt2" "%s" >> "%t"
// RUN: %diff "%t.1.smt2" "%t.2.smt2"

// The checker orders these axioms by their content hashes, so if those hashes changed from process to process, the
// two runs would almost never send them to the solver in the same order.
axiom 2147483648 > 0;
axiom 4294967296 > 0;
axiom 9223372036854775808 > 0;
axiom 18446744073709551616 > 0;
axiom 340282366920938463463374607431768211456 > 0;
axiom 115792089237316195423570985008687907853269984665640564039457584007913129639936 > 0;

procedure P() { assert true; }
