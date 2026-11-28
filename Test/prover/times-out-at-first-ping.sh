#!/bin/bash
# Runs out of its hard time limit, as z3 -T does, before it answers the first ping.
while read -r line; do
  if [ "$line" = "(get-info :name)" ]; then
    echo timeout
    exit 0
  fi
done
