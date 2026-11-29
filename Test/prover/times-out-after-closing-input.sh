#!/bin/bash
# Stops reading as it answers the first ping and exits, leaving its `timeout` to a process that prints it a second
# later, after Boogie's next write has failed.
while read -r line; do
  if [ "$line" = "(get-info :name)" ]; then
    (sleep 1; echo timeout) </dev/null &
    exec 0<&-
    echo '(:name "mock")'
    exit 0
  fi
done
