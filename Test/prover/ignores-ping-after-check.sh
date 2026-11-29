#!/bin/bash
# Never answers the ping after a check.
after_check=
while read -r cmd ; do
    case $cmd in
      "(pop 1)"         ) after_check=1 ;;
      *get-info*name*   ) [ -z "$after_check" ] && echo "(:name \"Z3\")" ;;
      *get-info*rlimit* ) echo "(:rlimit 0)" ;;
      *check-sat*       ) echo "unsat" ;;
    esac
done
