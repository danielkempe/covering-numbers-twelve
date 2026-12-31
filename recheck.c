// Independent check of the certificates written by prove.cpp. Integer arithmetic only.
// Reads the proof tree from standard input and rebuilds every state from scratch rules:
//   root: two points with block sets A = {0..r-1}, T meeting A in m blocks
//   B S a : split on "at least a points have block set S" / "at most a-1 do"
//   O x   : block x already holds more than k points
//   L W y0..y(b-1) [S:z ...] : sum over blocks of y*(room) + sum of z*(allowance) < W*(points left),
//           while every set still allowed weighs at least W
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static int v, k, b, r, m, N;
static int lo[400][2048], hi[400][2048]; // hi = -1: no limit
static char line[4000];
static ll closed, nodes;
static void die(const char *s) { printf("REJECTED: %s (node %lld)\n", s, nodes); exit(1); }
static int pc(int x) { return __builtin_popcount(x); }
// set hi = 0 for everything that cannot sit alongside a newly required set S
static void forbid(int d, int S) {
    for (int X = 0; X < N; X++) if (hi[d][X]) {
        int bad = !(X & S) || (pc(X) == r && pc(S) == r && X != S && pc(X & S) < m);
        for (int Y = 1; Y < N && !bad; Y++) if (lo[d][Y] && !(X & S & Y)) bad = 1;
        if (bad) { if (lo[d][X]) die("required sets clash"); hi[d][X] = 0; }
    }
}
static int req[400][64], nreq[400];
static void forbid_fast(int d, int S) { // same as forbid, using the list of required sets
    for (int X = 0; X < N; X++) if (hi[d][X]) {
        int bad = !(X & S) || (pc(X) == r && pc(S) == r && X != S && pc(X & S) < m);
        for (int i = 0; i < nreq[d] && !bad; i++) if (!(X & S & req[d][i])) bad = 1;
        if (bad) { if (lo[d][X]) die("required sets clash"); hi[d][X] = 0; }
    }
}
static void visit(int d) {
    if (d > 398) die("too deep");
    if (!fgets(line, sizeof line, stdin)) die("certificate ends early");
    nodes++;
    int load[16] = {0}; ll placed = 0;
    for (int i = 0; i < nreq[d]; i++) { int S = req[d][i], c = lo[d][S]; placed += c; for (int x = 0; x < b; x++) if (S >> x & 1) load[x] += c; }
    if (line[0] == 'O') { int x = atoi(line + 2); if (load[x] <= k) die("block is not over full"); closed++; return; }
    if (line[0] == 'L') {
        char *p = line + 1; ll W = strtoll(p, &p, 10), y[16], tot = 0; if (W <= 0) die("bad W");
        for (int x = 0; x < b; x++) { y[x] = strtoll(p, &p, 10); if (y[x] < 0 || load[x] > k) die("bad weight"); tot += y[x] * (k - load[x]); }
        static ll z[2048]; int used[64], nu = 0;
        while (*p == ' ') { int S = strtol(p, &p, 10); if (*p != ':') die("format"); z[S] = strtoll(p + 1, &p, 10); used[nu++] = S; if (hi[d][S] < 0 || z[S] < 0) die("no limit on that set"); tot += z[S] * (hi[d][S] - lo[d][S]); }
        static ll w[2048]; w[0] = 0;
        for (int S = 1; S < N; S++) { w[S] = w[S & (S - 1)] + y[__builtin_ctz(S)]; if (hi[d][S] && w[S] + z[S] < W) die("a set weighs too little"); }
        while (nu) z[used[--nu]] = 0;
        if (tot >= W * (v - placed)) die("bound too weak");
        closed++; return;
    }
    if (line[0] != 'B') die("unknown line");
    int S, a; sscanf(line + 1, "%d %d", &S, &a);
    if (S <= 0 || S >= N || a <= lo[d][S] || !hi[d][S]) die("bad split");
    memcpy(lo[d + 1], lo[d], N * sizeof(int)); memcpy(hi[d + 1], hi[d], N * sizeof(int)); nreq[d + 1] = nreq[d]; memcpy(req[d + 1], req[d], sizeof req[d]);
    if (hi[d][S] > 0 && a > hi[d][S]) die("split above limit");
    if (!lo[d][S]) { req[d + 1][nreq[d + 1]++] = S; }
    lo[d + 1][S] = a; if (!lo[d][S]) forbid_fast(d + 1, S);
    visit(d + 1);
    memcpy(lo[d + 1], lo[d], N * sizeof(int)); memcpy(hi[d + 1], hi[d], N * sizeof(int)); nreq[d + 1] = nreq[d]; memcpy(req[d + 1], req[d], sizeof req[d]);
    hi[d + 1][S] = a - 1;
    visit(d + 1);
}
int main(void) {
    if (!fgets(line, sizeof line, stdin) || sscanf(line, "P %d %d %d %d %d", &v, &k, &b, &r, &m) != 5) die("header");
    N = 1 << b;
    for (int S = 0; S < N; S++) hi[0][S] = pc(S) >= r ? -1 : 0;
    int A = (1 << r) - 1, T = ((1 << m) - 1) | (((1 << (r - m)) - 1) << r);
    if (pc(T) != r || pc(A & T) != m || T >= N) die("root");
    lo[0][A] = 1; req[0][nreq[0]++] = A; forbid_fast(0, A);
    lo[0][T] = 1; req[0][nreq[0]++] = T; forbid_fast(0, T);
    visit(0);
    if (fgets(line, sizeof line, stdin)) die("left over lines");
    printf("OK v=%d k=%d b=%d m=%d: %lld closed cases, %lld nodes\n", v, k, b, m, closed, nodes);
}
