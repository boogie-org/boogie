#!/bin/bash
# Passes everything to z3 until the second (check-sat), where it runs out of its hard time limit, as z3 -T does.
exec 3> >(exec z3 "$@")
while IFS= read -r line; do
  if [ "$line" = "(check-sat)" ]; then
    checks=$((checks + 1))
    if [ "$checks" = 2 ]; then
      echo timeout
      exit 0
    fi
  fi
  printf '%s\n' "$line" >&3
done
