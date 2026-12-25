#!/bin/sh
# A solver that takes 4 s to start reading.
sleep 4
exec z3 "$@"
