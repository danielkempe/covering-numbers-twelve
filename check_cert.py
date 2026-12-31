"""Independent checker for the impossibility certificates. Written separately from the prover.

It never uses floating point or a solver. It works directly with subsets of the blocks
(bit masks), where the prover works with segments and count vectors, so the two share
neither code nor representation.

usage: python3 check_cert.py file.cert
Header: P v k b r m
  m > 0: any three points share a block; every point has degree >= r; two points of degree r
         meet in exactly m blocks, and no two different r-sets meet in fewer.
  m = 0: any two points share a block; every point has degree >= 1.
Accepting means: v such points cannot exist with every block holding at most k of them.
"""
import sys
import numpy as np


def run(path):
    lines = [l.split() for l in open(path)]
    v, k, b, r, m = map(int, lines[0][1:])
    assert lines[0][0] == "P"
    full = 1 << b
    bits = np.array([[s >> i & 1 for i in range(b)] for s in range(full)], dtype=np.int64)
    size = bits.sum(axis=1)
    masks = np.arange(full)

    def place(state, mask):
        """a point with block set `mask` exists; return the state for the rest"""
        segs, placed, ok = state
        ok = ok & ((masks & mask) != 0)
        if m > 0:
            for q in placed:
                ok = ok & ((masks & mask & q) != 0)
            if bin(mask).count("1") == r:
                ok = ok & ((size != r) | (masks == mask) | (size[masks & mask] >= m))
        new = []
        for seg in segs:
            inside = [x for x in seg if mask >> x & 1]
            outside = [x for x in seg if not mask >> x & 1]
            if inside:
                new.append(inside)
            if outside:
                new.append(outside)
        return new, placed + [mask], ok

    def orbit(segs, c):
        """all masks with c_i blocks from segment i, as a boolean table"""
        hit = np.ones(full, dtype=bool)
        for seg, ci in zip(segs, c):
            hit &= bits[:, seg].sum(axis=1) == ci
        return hit

    def rep(segs, c):
        return sum(1 << x for seg, ci in zip(segs, c) for x in seg[:ci])

    state = ([list(range(b))], [], size >= max(1, r))
    if m > 0:
        A = (1 << r) - 1
        T = ((1 << m) - 1) | (((1 << (r - m)) - 1) << r)
        assert T < full
        state = place(place(state, A), T)
    stack, pos, leaves = [state], 1, 0
    while stack:
        segs, placed, ok = stack.pop()
        load = [sum(q >> x & 1 for q in placed) for x in range(b)]
        assert max(load) <= k
        line = lines[pos]
        pos += 1
        nums = list(map(int, line[1:]))
        if line[0] == "L":
            W, Y = nums[0], nums[1:]
            assert W > 0 and min(Y) >= 0 and len(Y) == len(segs)
            y = np.zeros(b, dtype=np.int64)
            for seg, w in zip(segs, Y):
                y[seg] = w
            assert not ok.any() or (bits[ok] @ y).min() >= W, "weights too small"
            room = sum(int(y[x]) * (k - load[x]) for x in range(b))
            assert room < W * (v - len(placed)), "bound not strong enough"
            leaves += 1
        else:
            assert line[0] in "NF" and len(nums) == len(segs)
            assert all(0 <= c <= len(s) for c, s in zip(nums, segs))
            mask = rep(segs, nums)
            stack.append((segs, placed, ok & ~orbit(segs, nums)))
            if line[0] == "F":
                assert any(mask >> x & 1 and load[x] >= k for x in range(b)), "no block is full"
            else:
                stack.append(place((segs, placed, ok), mask))
    assert pos == len(lines), "unused lines"
    return v, k, b, r, m, leaves


if __name__ == "__main__":
    for p in sys.argv[1:]:
        v, k, b, r, m, n = run(p)
        print(f"OK {p.split('/')[-1]}: v={v} k={k} b={b} r={r} m={m}, {n} closed cases", flush=True)
