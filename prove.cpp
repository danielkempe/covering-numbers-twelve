// Proves that no (v,k,3) covering with b blocks exists, by exhaustive case analysis.
//
//   prove v k b r m [certificate-file]
//
// Dual view. Give each point p the set S_p of blocks containing it, a subset of
// {0..b-1}. A covering is then v such sets (repeats allowed) where
//   (1) any three of them share a block, and
//   (2) each block lies in at most k of them.
// Every point lies in at least r blocks, and when (r+1)v > kb some point lies in exactly r.
// Let m be the smallest intersection between two r-sets that occur. Up to relabelling
// blocks, the pair realising it is fixed, so there is one run for each m.
//
// Search. w_S = number of points with S_p = S, with bounds lo_S <= w_S <= hi_S. A linear
// programme gives an upper bound on the number of points. If the bound is below v the node
// is closed. The closing certificate is a vector of integers checked in exact arithmetic,
// so the floating point solver is never trusted. Otherwise branch on one w_S.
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

static int v, k, b, r, m;
static const ll Q = 1 << 20;
static FILE *cert;
static ll nodes, leaves, maxdepth;
static double t0;
static double now() { return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count(); }

struct Up { int S, hi; };              // finite positive upper bounds
struct Node {
    vector<int> cols;                  // sets still allowed (hi > 0)
    vector<pair<int,int>> lo;          // sets forced to occur, with multiplicity
    vector<Up> up;
};

// LP: maximise sum x_j, A x <= rhs, x >= 0, by primal simplex on a dense tableau inverse.
static const int MR = 64;
struct LP {
    int R, n;
    vector<int> col;                   // set of each column
    vector<int> uprow;                 // extra row for a column with an upper bound, or -1
    double Binv[MR][MR], xb[MR], y[MR];
    int basis[MR];                     // >=0 column, <0 slack ~row
    double solve(const vector<double> &rhs) {
        for (int i = 0; i < R; i++) {
            for (int j = 0; j < R; j++) Binv[i][j] = i == j;
            xb[i] = rhs[i]; basis[i] = ~i;
        }
        for (int it = 0; it < 4000; it++) {
            for (int j = 0; j < R; j++) { // y = c_B Binv
                double s = 0;
                for (int i = 0; i < R; i++) if (basis[i] >= 0) s += Binv[i][j];
                y[j] = s;
            }
            double best = 1e-9; int e = -1; bool slack = false;
            // reduced cost of column j: 1 - sum_{B in S} y_B - y_up; table by halves for speed
            static double lowt[256], hight[256];
            int h1 = min(b, 8), h2 = b - h1;
            lowt[0] = hight[0] = 0;
            for (int s = 1; s < 1 << h1; s++) lowt[s] = lowt[s & (s - 1)] + y[__builtin_ctz(s)];
            for (int s = 1; s < 1 << h2; s++) hight[s] = hight[s & (s - 1)] + y[h1 + __builtin_ctz(s)];
            for (int j = 0; j < n; j++) {
                double d = 1 - lowt[col[j] & 255] - hight[col[j] >> 8];
                if (uprow[j] >= 0) d -= y[uprow[j]];
                if (d > best) { best = d; e = j; slack = false; }
            }
            for (int i = 0; i < R; i++) if (-y[i] > best) { best = -y[i]; e = i; slack = true; }
            if (e < 0) break;
            double d[MR];
            for (int i = 0; i < R; i++) {
                double s = 0;
                if (slack) s = Binv[i][e];
                else {
                    for (int S = col[e]; S; S &= S - 1) s += Binv[i][__builtin_ctz(S)];
                    if (uprow[e] >= 0) s += Binv[i][uprow[e]];
                }
                d[i] = s;
            }
            double th = 1e300; int l = -1;
            for (int i = 0; i < R; i++) if (d[i] > 1e-9) {
                double q = xb[i] / d[i];
                if (q < th - 1e-12 || (q < th + 1e-12 && l >= 0 && d[i] > d[l])) { th = q; l = i; }
            }
            if (l < 0) break; // unbounded cannot happen
            double pv = d[l];
            for (int j = 0; j < R; j++) Binv[l][j] /= pv;
            xb[l] = th;
            for (int i = 0; i < R; i++) if (i != l && d[i] != 0) {
                for (int j = 0; j < R; j++) Binv[i][j] -= d[i] * Binv[l][j];
                xb[i] -= d[i] * th;
            }
            basis[l] = slack ? ~e : e;
        }
        double s = 0;
        for (int i = 0; i < R; i++) if (basis[i] >= 0) s += xb[i];
        return s;
    }
};

static bool meets(int A, int B, int C) { return (A & B & C) != 0; }

// is S compatible with every pair of forced sets (and the smallest-intersection rule)?
static bool compatible(int S, const vector<pair<int,int>> &lo) {
    for (size_t i = 0; i < lo.size(); i++) {
        int X = lo[i].first & S;
        if (!X) return false;
        if (__builtin_popcount(S) == r && __builtin_popcount(lo[i].first) == r && S != lo[i].first
            && __builtin_popcount(X) < m) return false;
        for (size_t j = 0; j < i; j++) if (!(X & lo[j].first)) return false;
    }
    return true;
}

static void search(Node &N, int depth) {
    nodes++;
    maxdepth = max<ll>(maxdepth, depth);
    if (nodes % 200000 == 0) fprintf(stderr, "  m=%d nodes %lld leaves %lld depth %d  %.0fs\n", m, nodes, leaves, depth, now() - t0);
    static LP lps[400];
    LP &L = lps[depth];
    vector<ll> rhsi(b, k);
    ll base = 0;
    for (auto &p : N.lo) { base += p.second; for (int B = 0; B < b; B++) if (p.first >> B & 1) rhsi[B] -= p.second; }
    bool neg = false; int negB = -1;
    for (int B = 0; B < b; B++) if (rhsi[B] < 0) { neg = true; negB = B; }
    if (neg) { // a block already holds too many points
        leaves++;
        if (cert) fprintf(cert, "O %d\n", negB);
        return;
    }
    L.R = b; L.col = N.cols; L.n = N.cols.size(); L.uprow.assign(L.n, -1);
    vector<ll> R2 = rhsi;
    for (auto &u : N.up) {
        int l = 0; for (auto &p : N.lo) if (p.first == u.S) l = p.second;
        for (int j = 0; j < L.n; j++) if (L.col[j] == u.S) { L.uprow[j] = L.R++; R2.push_back(u.hi - l); }
    }
    if (L.R > MR) { fprintf(stderr, "too many rows\n"); exit(3); }
    vector<double> rhs(R2.size());
    for (size_t i = 0; i < R2.size(); i++) rhs[i] = R2[i] + 1e-7 * (1 + (i * 7919 % 13)); // break ties; harmless, see above
    double val = L.solve(rhs) + base;
    if (val < v + 0.01) { // try to close with an exact integer certificate
        vector<ll> Y(L.R);
        for (int i = 0; i < L.R; i++) Y[i] = max<ll>(0, (ll)ceil(L.y[i] * Q - 1e-6));
        ll worst = Q;
        for (int j = 0; j < L.n; j++) {
            ll s = L.uprow[j] >= 0 ? Y[L.uprow[j]] : 0;
            for (int S = L.col[j]; S; S &= S - 1) s += Y[__builtin_ctz(S)];
            worst = min(worst, s);
        }
        // scale by worst rather than Q, so rounding can never make the bound unsound
        ll tot = 0; for (int i = 0; i < L.R; i++) tot += Y[i] * R2[i];
        if (worst > 0 && tot < worst * (v - base)) {
            leaves++;
            if (cert) {
                fprintf(cert, "L %lld", worst);
                for (int i = 0; i < b; i++) fprintf(cert, " %lld", Y[i]);
                for (int j = 0; j < L.n; j++) if (L.uprow[j] >= 0 && Y[L.uprow[j]]) fprintf(cert, " %d:%lld", L.col[j], Y[L.uprow[j]]);
                fprintf(cert, "\n");
            }
            return;
        }
    }
    // support of the LP solution, including forced sets
    vector<pair<double,int>> sup;
    for (int i = 0; i < L.R; i++) if (L.basis[i] >= 0 && L.xb[i] > 1e-5) sup.push_back({L.xb[i], L.col[L.basis[i]]});
    vector<int> forced; for (auto &p : N.lo) forced.push_back(p.first);
    auto isforced = [&](int S) { return find(forced.begin(), forced.end(), S) != forced.end(); };
    int pick = -1; double bestc = 0;
    for (auto &a : sup) if (!isforced(a.second)) {
        double c = 0;
        for (auto &q : sup) if (q.second != a.second) {
            for (int f : forced) if (!meets(a.second, q.second, f)) { c += q.first * 3; break; }
            if (__builtin_popcount(a.second) == r && __builtin_popcount(q.second) == r && __builtin_popcount(a.second & q.second) < m) c += q.first * 3;
            for (auto &s : sup) if (s.second < q.second && !meets(a.second, q.second, s.second)) c += min(q.first, s.first);
        }
        if (c > 0) { c = c * a.first; if (c > bestc) { bestc = c; pick = a.second; } }
    }
    int at = 1; // branch w <= at-1  or  w >= at
    if (pick < 0) { // the solution breaks no intersection rule: go for whole numbers
        double bf = 1e-4;
        for (auto &a : sup) {
            double fr = fabs(a.first - round(a.first));
            if (fr > bf) { bf = fr; pick = a.second; int l = 0; for (auto &p : N.lo) if (p.first == pick) l = p.second; at = l + (int)floor(a.first) + 1; }
        }
        if (pick < 0) {
            printf("COVERING FOUND v=%d k=%d b=%d:", v, k, b);
            for (auto &a : sup) printf(" %d x%d", a.second, (int)round(a.first));
            for (auto &p : N.lo) printf(" +%d x%d", p.first, p.second);
            printf("\n"); exit(10);
        }
    }
    if (cert) fprintf(cert, "B %d %d\n", pick, at);
    { // w >= at
        Node C; C.lo = N.lo; bool had = false;
        for (auto &p : C.lo) if (p.first == pick) { p.second = at; had = true; }
        if (!had) C.lo.push_back({pick, at});
        for (int S : N.cols) if (had || compatible(S, C.lo)) C.cols.push_back(S);
        for (auto &u : N.up) if (find(C.cols.begin(), C.cols.end(), u.S) != C.cols.end()) C.up.push_back(u);
        search(C, depth + 1);
    }
    { // w <= at-1
        Node C; C.lo = N.lo;
        if (at == 1) {
            for (int S : N.cols) if (S != pick) C.cols.push_back(S);
            for (auto &u : N.up) if (u.S != pick) C.up.push_back(u);
        } else {
            C.cols = N.cols; C.up = N.up; bool had = false;
            for (auto &u : C.up) if (u.S == pick) { u.hi = min(u.hi, at - 1); had = true; }
            if (!had) C.up.push_back({pick, at - 1});
        }
        search(C, depth + 1);
    }
}

int main(int argc, char **argv) {
    if (argc < 6) return 2;
    v = atoi(argv[1]); k = atoi(argv[2]); b = atoi(argv[3]); r = atoi(argv[4]); m = atoi(argv[5]);
    if ((r + 1) * v <= k * b) { fprintf(stderr, "no point is forced to have degree r\n"); return 2; }
    if (argc > 6) cert = fopen(argv[6], "w");
    t0 = now();
    int A = (1 << r) - 1;                                // {0..r-1}
    int T = ((1 << m) - 1) | (((1 << (r - m)) - 1) << r); // meets A in exactly m
    if (2 * r - m > b) { printf("m=%d impossible: two such sets do not fit in %d blocks\n", m, b); return 0; }
    Node root; root.lo = {{A, 1}, {T, 1}};
    for (int S = 1; S < 1 << b; S++) if (__builtin_popcount(S) >= r && compatible(S, root.lo)) root.cols.push_back(S);
    if (cert) fprintf(cert, "P %d %d %d %d %d\n", v, k, b, r, m);
    search(root, 0);
    if (cert) fclose(cert);
    printf("PROVED v=%d k=%d b=%d m=%d: nodes %lld, leaves %lld, depth %lld, %.1fs\n", v, k, b, m, nodes, leaves, maxdepth, now() - t0);
}
