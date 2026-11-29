#!/bin/bash
# Writes to stderr before anything else, as a solver rejecting one of its own options does, then answers.
echo "unknown option: --nonsense" >&2
while read -r line; do
  case "$line" in
    "(get-info :name)") echo '(:name "mock")' ;;
    "(check-sat)") echo unsat ;;
    "(get-info :rlimit)") echo "(:rlimit 0)" ;;
  esac
done
