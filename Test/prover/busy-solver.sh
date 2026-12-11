#!/bin/bash
# Answers like z3 until a check, which it works on until its input closes. Then it answers it, even if no one is left to
# read the answer, and works on for a minute without reading. Boogie takes that answer and goes on with the check, so
# it can finish while it is still stopping the solver.
trap '' PIPE
while read cmd ; do
    case $cmd in
      *get-info*name*   ) echo "(:name \"Z3\")" ;;
      *get-info*rlimit* ) echo "(:rlimit 0)" ;;
      *check-sat*       )
        echo $$ > "$SOLVER_PID_FILE"
        cat > /dev/null
        echo unknown
        echo "(:name \"Z3\")"
        exec sleep 60 ;;
      *                 ) continue ;;
    esac
done
