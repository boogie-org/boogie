#!/bin/bash
# Answers the first $PINGS pings, and then says nothing more for as long as Boogie runs.
answered=0
while [ "$answered" -lt "$PINGS" ] && read -r line; do
  if [ "$line" = "(get-info :name)" ]; then echo '(:name "mock")'; answered=$((answered + 1)); fi
done
cat > /dev/null
while kill -0 "$PPID" 2>/dev/null; do sleep 0.1; done
