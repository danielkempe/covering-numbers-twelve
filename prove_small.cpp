// Compact impossibility proofs for coverings, fast version of prove4.cpp.
//
//   prove5 v k b r m certificate-file [eps]
//
// The b blocks are kept as consecutive segments. Every point already placed contains all or
// none of each segment, so blocks inside a segment are interchangeable, and all that matters
// about a new point is HOW MANY blocks of each segment contain it: a count vector c.
//   N c   some other point has count vector c, or none does. In the first case, relabel so it
//         holds the first c_i blocks of segment i, and split the segments there.
//   F c   as N, but a block it needs is already full, so only the second case is left.
//   L     closed: weights y_i on the segments prove the remaining points do not fit.
// m > 0: any three points share a block, every point has degree >= r, and two points of
//        degree r meet in exactly m blocks with no two meeting in fewer.
// m = 0: only every two points must share a block.
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
typedef long long ll;
static const int MS = 14;             // most segments (b may not exceed this)
static int v, k, b, r, m;
static double EPS = 0.003;
static ll nodes, leaves;
static int deepest;
static FILE *cert;
static double t0, treedone;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

struct Col { uint8_t c[MS]; };
struct State {
    int a = 0, left = 0;               // number of segments, points still to place
    int seg[MS], cap[MS];              // size of each segment, room left in each block there
    vector<uint16_t> all;              // every point placed, repeats included
    vector<uint16_t> P;                // different patterns placed, as bit masks over segments
    vector<Col> cols;                  // count vectors still allowed
};
struct Res { double val = 0; bool closed = false; ll W = 0; ll Y[MS]; int ns = 0; double sx[MS]; int sc[MS]; };

static inline bool same(const Col &c, const State &s, uint16_t p) {
    for (int i = 0; i < s.a; i++) if (c.c[i] != ((p >> i & 1) ? s.seg[i] : 0)) return false;
    return true;
}
static bool isplaced(const Col &c, const State &s) { for (uint16_t p : s.P) if (same(c, s, p)) return true; return false; }

// upper bound on how many more points fit, by the simplex method; closing is exact
static void bound(const State &s, Res &R) {
    static double C[MS][1 << MS] __attribute__((aligned(64))), red[1 << MS] __attribute__((aligned(64)));
    int a = s.a, n = s.cols.size();
    R.closed = false; R.ns = 0;
    double rhs[MS], B[MS][MS], x[MS], y[MS], d[MS]; int bas[MS];
    for (int i = 0; i < a; i++) {
        rhs[i] = (double)s.seg[i] * s.cap[i];
        for (int j = 0; j < n; j++) C[i][j] = s.cols[j].c[i];
        for (int j = 0; j < a; j++) B[i][j] = i == j;
        x[i] = rhs[i] + 1e-7 * (1 + i * 7919 % 13); bas[i] = ~i;
    }
    for (int it = 0; it < 3000; it++) {
        for (int j = 0; j < a; j++) { double t = 0; for (int i = 0; i < a; i++) if (bas[i] >= 0) t += B[i][j]; y[j] = t; }
        for (int j = 0; j < n; j++) red[j] = 1;
        for (int i = 0; i < a; i++) { double yi = y[i]; if (yi != 0) for (int j = 0; j < n; j++) red[j] -= yi * C[i][j]; }
        double best = 0; for (int j = 0; j < n; j++) best = red[j] > best ? red[j] : best;
        int e = -1; bool sl = false;
        if (best > 1e-9) { for (int j = 0; j < n; j++) if (red[j] == best) { e = j; break; } } else best = 1e-9;
        for (int i = 0; i < a; i++) if (-y[i] > best) { best = -y[i]; e = i; sl = true; }
        if (e < 0) break;
        for (int i = 0; i < a; i++) { double t = 0; if (sl) t = B[i][e]; else for (int q = 0; q < a; q++) t += B[i][q] * s.cols[e].c[q]; d[i] = t; }
        double th = 1e300; int l = -1;
        for (int i = 0; i < a; i++) if (d[i] > 1e-9) { double q = x[i] / d[i]; if (q < th - 1e-12 || (q < th + 1e-12 && l >= 0 && d[i] > d[l])) { th = q; l = i; } }
        if (l < 0) break;
        double pv = d[l]; for (int j = 0; j < a; j++) B[l][j] /= pv; x[l] = th;
        for (int i = 0; i < a; i++) if (i != l && d[i] != 0) { for (int j = 0; j < a; j++) B[i][j] -= d[i] * B[l][j]; x[i] -= d[i] * th; }
        bas[l] = sl ? ~e : e;
    }
    R.val = 0;
    for (int i = 0; i < a; i++) if (bas[i] >= 0) { R.val += x[i]; if (x[i] > 1e-5) { R.sx[R.ns] = x[i]; R.sc[R.ns++] = bas[i]; } }
    if (s.left == 0) return;            // every point is placed: a covering, never a closed case
    if (R.val > s.left + 1e-4) return;
    if (n == 0) { if (s.left > 0) { R.closed = true; R.W = 1; for (int i = 0; i < a; i++) R.Y[i] = 0; } return; }
    static const ll Qs[] = {1,2,3,4,5,6,7,8,9,10,12,15,18,20,24,30,36,42,60,84,120,210,420,840,2520,5040,100000};
    for (ll q : Qs) {
        ll Y[MS], tot = 0; for (int i = 0; i < a; i++) { Y[i] = max<ll>(0, llround(y[i] * q)); tot += Y[i] * s.seg[i] * s.cap[i]; }
        // smallest weight of an allowed vector, in exact whole numbers
        ll W = 1LL << 60, need = tot / s.left + 1; // must exceed tot / left
        for (int j = 0; j < n && W >= need; j++) { ll t = 0; for (int i = 0; i < a; i++) t += Y[i] * s.cols[j].c[i]; W = min(W, t); }
        if (W > 0 && W >= need && tot < W * s.left) { R.closed = true; R.W = W; memcpy(R.Y, Y, sizeof Y); return; }
    }
}

static void present(const State &s, const Col &c, State &t) {
    int f[MS], g[MS]; t.a = 0; t.left = s.left - 1; t.P.clear(); t.cols.clear(); uint16_t np = 0; int size = 0;
    for (int i = 0; i < s.a; i++) {
        f[i] = g[i] = -1; size += c.c[i];
        if (c.c[i] > 0) { f[i] = t.a; t.seg[t.a] = c.c[i]; t.cap[t.a] = s.cap[i] - 1; np |= 1 << t.a; t.a++; }
        if (c.c[i] < s.seg[i] || c.c[i] == 0) { g[i] = t.a; t.seg[t.a] = s.seg[i] - c.c[i]; t.cap[t.a] = s.cap[i]; t.a++; }
    }
    for (uint16_t p : s.P) { uint16_t q = 0; for (int i = 0; i < s.a; i++) if (p >> i & 1) { if (f[i] >= 0) q |= 1 << f[i]; if (g[i] >= 0) q |= 1 << g[i]; } t.P.push_back(q); }
    uint16_t need[64]; int nn = 0; need[nn++] = np;
    if (m > 0) for (uint16_t p : t.P) { uint16_t q = p & np; bool dup = false; for (int i = 0; i < nn; i++) if ((need[i] & q) == need[i]) dup = true; if (!dup) need[nn++] = q; }
    t.cols.reserve(s.cols.size() * 2);
    for (const Col &o : s.cols) {
        Col cur; memset(&cur, 0, sizeof cur); int osz = 0; for (int i = 0; i < s.a; i++) osz += o.c[i];
        // odometer over the number taken from the first part of each split segment
        int lo[MS], hi[MS], x[MS];
        for (int i = 0; i < s.a; i++) {
            if (f[i] < 0) lo[i] = hi[i] = 0;
            else if (g[i] < 0) lo[i] = hi[i] = o.c[i];
            else { lo[i] = max(0, (int)o.c[i] - (s.seg[i] - c.c[i])); hi[i] = min<int>(o.c[i], c.c[i]); }
            x[i] = lo[i];
        }
        for (;;) {
            uint16_t nz = 0; int ov = 0;
            for (int i = 0; i < s.a; i++) {
                if (f[i] >= 0) { cur.c[f[i]] = x[i]; ov += x[i]; if (x[i]) nz |= 1 << f[i]; }
                if (g[i] >= 0) { int w = o.c[i] - x[i]; cur.c[g[i]] = w; if (w) nz |= 1 << g[i]; }
            }
            bool ok = !(m > 0 && osz == r && size == r && ov < m);
            for (int i = 0; i < nn && ok; i++) if (!(nz & need[i])) ok = false;
            if (ok) t.cols.push_back(cur);
            int i = s.a - 1; while (i >= 0 && x[i] == hi[i]) { x[i] = lo[i]; i--; }
            if (i < 0) break;
            x[i]++;
        }
    }
    t.all.clear(); for (uint16_t p : s.all) { uint16_t q = 0; for (int i = 0; i < s.a; i++) if (p >> i & 1) { if (f[i] >= 0) q |= 1 << f[i]; if (g[i] >= 0) q |= 1 << g[i]; } t.all.push_back(q); }
    t.all.push_back(np);
    if (find(t.P.begin(), t.P.end(), np) == t.P.end()) t.P.push_back(np);
}
static void absent(const State &s, const Col &c, State &t) {
    t = s; for (size_t j = 0; j < t.cols.size(); j++) if (!memcmp(t.cols[j].c, c.c, s.a)) { t.cols.erase(t.cols.begin() + j); break; }
}
static bool full(const State &s, const Col &c) { for (int i = 0; i < s.a; i++) if (c.c[i] && s.cap[i] == 0) return true; return false; }

// how far a child goes towards being closed, from 0 to 1
static int RULE = 1; static double CAP = 50, FLOOR = 1e-3;
static double gain(const State &s, const Res &p, const Res &c, int placed) {
    if (RULE == 1) return c.closed ? CAP : max(FLOOR, p.val - c.val - placed);
    if (c.closed) return 1;
    double need = p.val - s.left + 0.05; if (need < 0.05) need = 0.05;
    return min(1.0, max(0.0, (p.val - c.val - placed) / need));
}
static double score(double x, double y) { if (RULE == 1) return x * y; return (min(x, y) + EPS) * (max(x, y) + EPS); }
static void found(const State &s, const Res &R) { // print the points as lists of blocks
    printf("COVERING FOUND v=%d k=%d b=%d\n", v, k, b);
    vector<uint16_t> pts = s.all;
    if (s.left > 0) for (int q = 0; q < R.ns; q++) for (uint16_t p : s.P) if (same(s.cols[R.sc[q]], s, p)) { for (int i = 0; i < (int)llround(R.sx[q]); i++) pts.push_back(p); break; }
    for (uint16_t p : pts) { int x = 0; for (int i = 0; i < s.a; i++) for (int j = 0; j < s.seg[i]; j++, x++) if (p >> i & 1) fprintf(stderr, "B%d ", x); fprintf(stderr, "\n"); }
    exit(10);
}

static void search(const State &s, int depth, double weight, const Res &R, const Col *goal, int copies) {
    nodes++; deepest = max(deepest, depth);
    if ((nodes & 0x7fff) == 0) { fprintf(stderr, "%d,%d m=%d: %lld nodes, %.4f done, %.0fs\n", v, k, m, nodes, treedone, now() - t0); if (cert) fflush(cert); }
    if (R.closed) {
        leaves++; treedone += weight;
        if (cert) { fprintf(cert, "L %lld", R.W); for (int i = 0; i < s.a; i++) fprintf(cert, " %lld", R.Y[i]); fprintf(cert, "\n"); }
        return;
    }
    if (s.left == 0) found(s, R);
    Col c; State bp, ba; Res rp, ra; bool f = false, have = false; int more = 0;
    if (goal && copies > 0) c = *goal;
    else {
        double bs = -1; bool whole = R.ns > 0, unplaced = false;
        for (int q = 0; q < R.ns; q++) { bool pl = isplaced(s.cols[R.sc[q]], s); if (!pl) unplaced = true; if (!pl || fabs(R.sx[q] - round(R.sx[q])) > 1e-4) whole = false; }
        if (whole && R.val > s.left - 1e-3) found(s, R);
        for (int q = 0; q < R.ns; q++) {
            const Col x = s.cols[R.sc[q]]; bool pl = isplaced(x, s);
            if (unplaced && pl) continue;
            if (!pl) {
                bool ff = full(s, x); State p, a; Res rx, ry; absent(s, x, a); bound(a, ry);
                double gx = RULE == 1 ? CAP : 1; if (!ff) { present(s, x, p); bound(p, rx); gx = gain(s, R, rx, 1); }
                double sc = score(gx, gain(s, R, ry, 0));
                if (sc > bs) { bs = sc; c = x; f = ff; bp = move(p); ba = move(a); rp = rx; ra = ry; have = true; more = 0; }
            } else {
                int fl = (int)floor(R.sx[q] + 1e-4); if (fabs(R.sx[q] - round(R.sx[q])) < 1e-4) { if (fl == 0) continue; fl--; }
                State p = s, t; bool ff = false; Col y = x; int done = 0;
                for (; done < fl; done++) { if (full(p, y)) { ff = true; break; } present(p, y, t); swap(p, t); }
                double gx = RULE == 1 ? CAP : 1, gy = gx;
                if (!ff) { Res z; State a; absent(p, y, a); bound(a, z); gy = gain(s, R, z, done);
                    if (!full(p, y)) { present(p, y, t); bound(t, z); gx = gain(s, R, z, done + 1); } }
                double sc = score(gx, gy);
                if (sc > bs) { bs = sc; c = x; have = false; more = fl; }
            }
        }
        if (bs < 0) { if (R.ns == 0) { fprintf(stderr, "stuck\n"); exit(4); } c = s.cols[R.sc[0]]; have = false; more = 0; }
        copies = more + 1;
    }
    if (!have) { f = full(s, c); if (!f) { present(s, c, bp); bound(bp, rp); } absent(s, c, ba); bound(ba, ra); }
    if (cert) { fprintf(cert, f ? "F" : "N"); for (int i = 0; i < s.a; i++) fprintf(cert, " %d", c.c[i]); fprintf(cert, "\n"); }
    if (!f) {
        Col again; memset(&again, 0, sizeof again); int j = 0; // the same set, written in the refined segments
        for (int i = 0; i < s.a; i++) { if (c.c[i] > 0) again.c[j++] = c.c[i]; if (c.c[i] < s.seg[i] || c.c[i] == 0) j++; }
        search(bp, depth + 1, weight / 2, rp, copies > 1 ? &again : nullptr, copies - 1);
        bp = State();
    }
    search(ba, depth + 1, f ? weight : weight / 2, ra, nullptr, 0);
}

int main(int argc, char **argv) {
    if (argc < 6) return 2;
    v = atoi(argv[1]); k = atoi(argv[2]); b = atoi(argv[3]); r = atoi(argv[4]); m = atoi(argv[5]);
    if (argc > 6 && argv[6][0] != '-') cert = fopen(argv[6], "w");
    if (argc > 7) EPS = atof(argv[7]);
    if (argc > 8) RULE = atoi(argv[8]);
    if (argc > 9) CAP = atof(argv[9]);
    if (argc > 10) FLOOR = atof(argv[10]);
    if (b > MS) { fprintf(stderr, "b too large\n"); return 2; }
    t0 = now();
    State s, t; s.a = 1; s.seg[0] = b; s.cap[0] = k; s.left = v;
    for (int i = max(1, r); i <= b; i++) { Col c; memset(&c, 0, sizeof c); c.c[0] = i; s.cols.push_back(c); }
    if (cert) fprintf(cert, "P %d %d %d %d %d\n", v, k, b, r, m);
    if (m > 0) { // place two r-sets meeting in exactly m blocks
        if (2 * r - m > b) { printf("m=%d does not fit\n", m); return 0; }
        Col c; memset(&c, 0, sizeof c); c.c[0] = r; present(s, c, t); swap(s, t);
        c.c[0] = m; c.c[1] = r - m; present(s, c, t); swap(s, t);
    }
    Res R; bound(s, R); search(s, 0, 1.0, R, nullptr, 0);
    if (cert) fclose(cert);
    printf("PROVED v=%d k=%d b=%d r=%d m=%d: nodes %lld, leaves %lld, depth %d, %.1fs\n", v, k, b, r, m, nodes, leaves, deepest, now() - t0);
}
