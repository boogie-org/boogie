#!/bin/bash
while read -r line; do
  printf '%s\n' "$line"
  if [[ $line == "(pop 1)" ]]; then echo "early" >&2; fi
done | "$(dirname "$0")/mocksolver.sh"
echo "late" >&2
