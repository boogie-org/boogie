#!/bin/bash
# Passes everything to z3, and exits as it receives the second (check-sat).
exec 3> >(exec z3 "$@")
while IFS= read -r line; do
  if [ "$line" = "(check-sat)" ]; then
    if [ -n "$checked" ]; then exit 0; fi
    checked=1
  fi
  printf '%s\n' "$line" >&3
done
