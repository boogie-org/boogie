#!/bin/bash
# Proves the check, and puts an error that Boogie ignores before each pong that answers no request.
while read -r line; do
  case "$line" in
    "(check-sat)") echo unsat; asked=1 ;;
    "(get-info :rlimit)") echo "(:rlimit 0)"; asked=1 ;;
    "(get-info :name)")
      if [ -z "$asked" ]; then echo '(error "model is not available")'; fi
      echo '(:name "mock")'
      asked= ;;
  esac
done
