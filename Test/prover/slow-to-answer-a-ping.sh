#!/bin/bash
# A working solver that is slow to say it is there. The ping is how Reset asks, and it is the wait that
# StartCheck's time limit covers, so this is enough to run that limit out before the check begins.
while read -r line; do
  case "$line" in
    "(get-info :name)") sleep 2; echo '(:name "mock")' ;;
    "(check-sat)") echo unsat ;;
    "(get-info :rlimit)") echo "(:rlimit 0)" ;;
  esac
done
