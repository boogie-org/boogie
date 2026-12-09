#!/bin/bash
# Answers every ping, and nothing else.
while read -r line; do
  if [ "$line" = "(get-info :name)" ]; then echo '(:name "mock")'; fi
done
