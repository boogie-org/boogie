#!/bin/bash
# Passes everything to z3, and exits as it receives the VC of a procedure's second split.
exec 3> >(exec z3 "$@")
while IFS= read -r line; do
  case "$line" in *"boogie-vc-id "*"_split1"*) exit 0 ;; esac
  printf '%s\n' "$line" >&3
done
