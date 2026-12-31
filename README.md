# Six covering numbers: eleven blocks are not enough

A (v,k,3) covering is a set of k-point blocks on v points such that every three points lie
together in some block. C(v,k,3) is the smallest possible number of blocks.

The March 2026 archive of the public table lists each of these as "11 or 12". The computations
here find that 11 is impossible in all six cases, so each value is 12.

| Result | Cases closed in the Lean proof | Lean time |
|---|---|---|
| C(25,14,3) = 12 | 349,080 | 4 min |
| C(29,16,3) = 12 | 88,714 | 1 min |
| C(31,17,3) = 12 | 40,015 | 30 s |
| C(36,20,3) = 12 | 1,070,054 | 15 min |
| C(40,22,3) = 12 | 463,986 | 6 min |
| C(42,23,3) = 12 | 310,348 | 4 min |

Each is a single Lean theorem with two halves: an explicit covering with 12 blocks exists, and
no covering has fewer. The 12-block coverings are in `designs/`.

In everyday terms, C(29,16,3) = 12 says: if 29 people meet in groups of 16, and every three of
them must be in the same group at least once, 12 groups are enough and 11 never are.

## Status

- Computer-assisted. The search, the proofs, the checkers and the Lean code were written by
  Claude (Anthropic) on 30 and 31 December 2026. Daniel Kempe started and directed the project
  and is publishing the results.
- Not peer reviewed. No mathematician has checked the argument yet. The most useful thing to
  read is the definition of a covering at the top of `lean/Eleven.lean`.
- No earlier claim for these six values turned up, but they may already be known. If you know of
  one, please open an issue.

## The argument

Suppose a covering has 11 blocks. Give each point p the set S(p) of blocks that contain it.
Then any three of these sets share a block, and each block lies in at most k of them.

1. **Every point lies in at least 6 blocks.** The other v-1 points, seen only on the blocks
   through p, must meet in pairs. With 5 blocks or fewer they do not fit, because v-1 is more
   than 9/5 of k-1. This is a known fact about pair coverings (Mills), re-proved here by
   certificate.
2. **More than k points lie in exactly 6 blocks.** The blocks have room for 11k points in
   total, and 7v - 11k is more than k in all six cases.
3. **Two of those points have different sets**, or some block would hold more than k points.
   Choose two such points that share as few blocks as possible, say m of them. Then m is 1 to 5,
   and up to renaming the blocks there is one starting position for each m.
4. **Every continuation fails.** The program splits into cases on which sets occur. It closes a
   case when whole-number weights on the blocks show that the remaining points cannot fit. A
   solver suggests the weights, but the check uses exact whole numbers only.

There are two versions of step 4. `prove.cpp` uses the symmetry between blocks only at the start,
and closes between 0.87 and 2.84 million cases for each value. `prove_small.cpp` uses it at
every step, which gives the smaller proofs in the table.

## How it was checked

- **Known answers.** The programs find the known coverings where one exists, such as
  C(11,6,3) = 11 and C(22,12,3) = 11. They also reproduce C(18,10,3) = 12 and C(20,11,3) = 12,
  first published by Rob Gardiner in October 2026.
- **Lean.** `lean/Eleven.lean` proves that if the checker accepts a certificate, no covering with
  11 blocks exists. That covers steps 1 to 4, starting from the plain definition of a covering.
  All six certificates are then checked by running that checker as compiled code
  (`native_decide`), so the results trust Lean's compiler as well as its kernel. The proof about
  the checker itself uses only Lean's three standard axioms.
- **Python checker.** `check_cert.py` accepts all 60 certificate files. It works with sets of
  blocks directly, and shares no code with the prover or with Lean.
- **C checker.** `recheck.c` verifies the larger proofs from `prove.cpp` for all six values, so
  each result has two different proofs. Damaged certificates are rejected.

## Run it

    sh lean/build.sh 31_17   # one result, about a minute (Lean 4.37)
    sh lean/build.sh         # all six, about half an hour
    bash recheck.sh          # the larger proofs, about 25 minutes
    gunzip -k certs/29_16_m3.cert.gz && python3 check_cert.py certs/29_16_m3.cert

    # make a certificate again: v k b r m file
    g++ -O3 -march=native -std=c++17 -o prove_small prove_small.cpp
    ./prove_small 29 16 11 6 3 new.cert 0.003 1 50 0.1

The certificates are compressed, and the largest is split into two pieces. `lean/build.sh` puts
them back together. Tested on Linux only.

## Prior work

As of 31 December 2026, no claim for these six values turned up in the La Jolla archive
(doi:10.5281/zenodo.19735294), arXiv:2610.31696, or the GitHub repositories renidrag/covering,
alejandrozarco/covering-numbers and yuanminjie1-max/covering-design-records, or in web
searches. The current lower bounds on the live table at coveringrepository.com could not be read,
so these should not be called new until that has been checked.

## Licence

MIT. See `LICENSE`.
