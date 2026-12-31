#!/bin/sh
# Needs Lean 4.37 on the PATH and nothing else.
#   sh build.sh              all six results, about half an hour
#   sh build.sh 31_17        just one, here C(31,17,3), about a minute
set -e
cd "$(dirname "$0")"
ulimit -s unlimited 2>/dev/null || true
export LEAN_PATH=.
# the largest certificate is stored in two pieces
big=../certs/36_20_m2.cert.gz
[ -f $big ] || cat $big.part1 $big.part2 > $big
for z in ../certs/*.cert.gz; do
  [ -f "${z%.gz}" ] || gunzip -k "$z"
done
for f in Engine Eleven; do
  lean -o $f.olean -i $f.ilean -c $f.c $f.lean
  leanc -c -O3 -fPIC -DLEAN_EXPORTING -o $f.o $f.c
done
leanc -shared -o libCover.so Engine.o Eleven.o
for c in ${@:-31_17 29_16 42_23 25_14 40_22 36_20}; do
  echo "checking C_${c}_3"
  lean --load-dynlib="$PWD/libCover.so" "$PWD/C_${c}_3.lean"
done
echo "all accepted"
