#!/bin/bash
# Usage: signal-when-busy.sh <signal> <pid file> <command...>
# Sends the signal to the command once its solver has written its pid to the file, and fails unless the signal ends the
# command and the solver does not outlive it. With - as the signal, the command has to end by itself.
signal=$1
export SOLVER_PID_FILE=$2
shift 2
rm -f "$SOLVER_PID_FILE"
# A background command ignores SIGINT and SIGQUIT, and SIGQUIT would dump core.
ulimit -c 0
perl -e '$SIG{INT} = $SIG{QUIT} = "DEFAULT"; exec @ARGV or die' "$@" > /dev/null &
command=$!
for _ in $(seq 300); do
  [ -s "$SOLVER_PID_FILE" ] && break
  kill -0 "$command" 2> /dev/null || break
  sleep 0.1
done
if ! solver=$(cat "$SOLVER_PID_FILE" 2> /dev/null) || [ -z "$solver" ]; then
  kill "$command" 2> /dev/null
  echo "The solver never wrote its pid."
  exit 1
fi
[ "$signal" = - ] || kill -"$signal" "$command"
wait "$command"
status=$?
if [ "$signal" != - ] && [ "$status" -ne $((128 + $(kill -l "$signal"))) ]; then
  kill "$solver"
  echo "The command exited with $status instead of ending on SIG$signal."
  exit 1
fi
for _ in $(seq 20); do
  kill -0 "$solver" 2> /dev/null || exit 0
  sleep 0.1
done
kill "$solver"
echo "The solver outlived the command."
exit 1
