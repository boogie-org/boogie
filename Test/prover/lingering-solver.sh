#!/bin/bash
# Answers like z3, but once its input closes, it works on for a minute instead of exiting.
echo $$ > "$SOLVER_PID_FILE"
while read cmd ; do
    case $cmd in
      *get-info*name*           ) echo "(:name \"Z3\")" ;;
      *get-info*rlimit*         ) echo "(:rlimit 0)" ;;
      *get-info*reason-unknown* ) echo "incomplete" ;;
      *check-sat*               ) echo unsat ;;
      *get-model*               ) echo "(error \"model is not available\")" ;;
      *                         ) continue ;;
    esac
done
exec sleep 60
