#!/bin/bash
# Closes its output as it receives the first ping, and goes on reading until its input ends.
while read -r line; do
  if [ "$line" = "(get-info :name)" ]; then exec 1>&-; fi
done
