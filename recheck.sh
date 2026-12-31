#!/bin/bash
# Re-runs all six proofs and pipes each one into the separate checker. About 25 minutes.
set -e
cd "$(dirname "$0")"
g++ -O3 -march=native -o prove prove.cpp
gcc -O3 -march=native -o recheck recheck.c
for c in "25 14" "29 16" "31 17" "36 20" "40 22" "42 23"; do
  set -- $c
  for m in 1 2 3 4 5; do
    rm -f pipe; mkfifo pipe
    ./prove $1 $2 11 6 $m pipe >/dev/null 2>&1 &
    ./recheck < pipe
  done
done
rm -f pipe
