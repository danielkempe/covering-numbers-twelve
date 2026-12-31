"""Independent covering design checker. Shares no code or method with cover.c.

usage: python3 check_cover.py v k t file
Reads one block per line (points numbered from 1).
"""
import sys
from itertools import combinations


def check(v, k, t, blocks):
    for n, blk in enumerate(blocks, 1):
        if len(blk) != k or len(set(blk)) != k:
            return False, f"block {n} does not have {k} different points"
        if min(blk) < 1 or max(blk) > v:
            return False, f"block {n} has a point outside 1..{v}"
    sets = [frozenset(blk) for blk in blocks]
    for sub in combinations(range(1, v + 1), t):
        need = frozenset(sub)
        if not any(need <= s for s in sets):
            return False, f"{sub} is not covered"
    return True, f"valid ({v},{k},{t}) covering with {len(blocks)} blocks"


if __name__ == "__main__":
    v, k, t = map(int, sys.argv[1:4])
    with open(sys.argv[4]) as f:
        blocks = [list(map(int, line.split())) for line in f if line.strip()]
    ok, why = check(v, k, t, blocks)
    print(("OK   " if ok else "BAD  ") + why)
    sys.exit(0 if ok else 1)
