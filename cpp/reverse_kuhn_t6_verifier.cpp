// =============================================================================
// Reverse-Kuhn Constant-Sum (-1) Pair-Matching Verifier for Erdos Problem #475
// Author: Bob Stolzberg (2026, Apache-2.0)
//
// Pure-mathematics standalone generator and independent from-scratch verifier
// for Erdos Problem #475 at |A| = p - 6 (5 omitted nonzero residues modulo p):
//   - Exhaustively enumerates canonical multiplicative Burnside orbits of
//     5-element omitted sets B subset F_p^x (checking exact orbit-size sum == C(p-1, 5)).
//   - Constructs an explicit ordering of A = F_p^x \ B via Constant-Sum (-1 mod p)
//     pair decomposition + Reverse-Kuhn hole-conserving augmenting BFS across
//     20 closed-form rational multipliers (10 pair-collapse + 10 parity-anchor).
//   - Independently verifies EVERY constructed ordering from scratch (element
//     count == p - 6, 0-exclusion, disjointness from B, element uniqueness,
//     and pairwise distinctness of all p - 6 nonempty partial sums mod p).
//   - Includes --self-test with planted corrupted orderings (duplicate partial
//     sum, forbidden element, duplicate element, wrong length) that MUST fail.
//
// Compile:
//   clang++ -O3 -std=c++17 -pthread cpp/reverse_kuhn_t6_verifier.cpp -o reverse_kuhn_t6_verifier
// =============================================================================

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <thread>
#include <vector>

static bool is_prime(int n) {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (int d = 3; int64_t(d) * d <= n; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}

static int mod_pow(int base, int exp, int mod) {
    int64_t res = 1;
    int64_t b = ((base % mod) + mod) % mod;
    for (int e = exp; e > 0; e >>= 1) {
        if (e & 1) res = (res * b) % mod;
        b = (b * b) % mod;
    }
    return int(res);
}

static inline int mod_norm(int64_t x, int p) {
    int64_t r = x % p;
    return int(r < 0 ? r + p : r);
}

// Half-scaled dual-involution base sequence L(p) on {1, ..., 2m} (p = 2m + 1):
// L[0] = m, L[2m-1] = 2m, and for 1 <= r <= m - 1, L[2r-1] + L[2r] = 2m == -1 (mod p).
static inline int elem_nat(int m, int i) {
    const int a = m / 2;
    const int b = m - 1 - a;
    if (i == 0) return m;
    if (i <= 2 * a) {
        int d = i - 1;
        int j = d / 2;
        return (d % 2 == 0) ? (2 * j + 1) : (2 * m - (2 * j + 1));
    }
    if (i <= 2 * m - 2) {
        int e = i - (2 * a + 1);
        int t = e / 2;
        return (e % 2 == 0) ? (2 * m - 2 * (b - t)) : (2 * (b - t));
    }
    return 2 * m;
}

// =============================================================================
// INDEPENDENT FROM-SCRATCH ORDERING VERIFIER (Shares Zero State With Solver)
// Checks directly from the FormalConjectures Erdos475.IsValidOrdering definition:
//   1. ord.size() == p - 6
//   2. Every x in ord lies in {1, ..., p - 1} \ B and occurs at most once
//   3. All nonempty prefix sums s_k = sum_{i=0}^{k-1} ord[i] mod p (1 <= k <= p-6)
//      are pairwise distinct (an intermediate or total sum equal to 0 is allowed).
// =============================================================================
static bool independent_verify_ordering(int p, const std::array<int, 5> &B, const std::vector<int> &ord) {
    const int T = p - 6;
    if (int(ord.size()) != T) return false;
    std::vector<uint8_t> seen_elem(p, 0);
    std::vector<uint8_t> seen_sum(p, 0);
    std::vector<uint8_t> is_omitted(p, 0);
    for (int b : B) {
        if (b <= 0 || b >= p || is_omitted[b]) return false;
        is_omitted[b] = 1;
    }
    int running = 0;
    for (int x : ord) {
        if (x <= 0 || x >= p) return false;
        if (is_omitted[x]) return false;
        if (seen_elem[x]) return false;
        seen_elem[x] = 1;
        running += x;
        if (running >= p) running -= p;
        if (seen_sum[running]) return false;
        seen_sum[running] = 1;
    }
    return true;
}

struct PrimeTables {
    int p = 0;
    int m = 0;
    int inv2 = 0;
    std::vector<int> inv;
    std::vector<int> elemL;

    explicit PrimeTables(int prime_p) : p(prime_p), m((prime_p - 1) / 2), inv(prime_p, 0), elemL(prime_p - 1, 0) {
        inv2 = (p + 1) / 2;
        for (int x = 1; x < p; ++x) inv[x] = mod_pow(x, p - 2, p);
        for (int i = 0; i < 2 * m; ++i) elemL[i] = elem_nat(m, i);
    }
};

struct KuhnNode {
    int empty_slot;
    int src_slot;
    int dst_slot;
    int placed_u;
    int parent;
    int nh;
    int holes[24];
};

struct KuhnWorkspace {
    std::vector<int> orig_u, pair_u, pair_v, val_to_slot, s_in, s_odd, countS;
    std::vector<uint8_t> slot_vis, forb_y;
    std::vector<KuhnNode> bfs;

    void ensure(int p) {
        if (int(countS.size()) < p) {
            orig_u.resize(p);
            pair_u.resize(p);
            pair_v.resize(p);
            val_to_slot.resize(p);
            s_in.resize(p);
            s_odd.resize(p);
            countS.resize(p);
            slot_vis.resize(p);
            forb_y.resize(p, 0);
            bfs.reserve(2048);
        }
    }
};

static inline bool orphan_split_prefilter(
    int p, int M, const int *fh, int nf, const int *bt, int nb, int guard_k
) {
    int fs[16], nfx = 0, cur = 0;
    for (int h = 0; h < nf; ++h) {
        cur += fh[h];
        if (cur >= p) cur -= p;
        for (int i = 0; i < nfx; ++i) if (fs[i] == cur) return false;
        fs[nfx++] = cur;
    }
    const int S = cur;
    for (int h = 0; h < nf - 1; ++h) {
        int df = S - fs[h];
        if (df < 0) df += p;
        if (df >= 1 && df <= M) return false;
    }
    int ct = S - M;
    if (ct < 0) ct += p;
    for (int b = 0; b < nb; ++b) {
        ct += bt[b];
        if (ct >= p) ct -= p;
        int df = S - ct;
        if (df < 0) df += p;
        if ((df == 0 && nf > 0) || (df >= 1 && df <= M)) return false;
        for (int i = 0; i < nfx; ++i) if (fs[i] == ct) return false;
        fs[nfx++] = ct;
    }
    if (guard_k > 0) {
        int mh = (p - 1) / 2;
        for (int i = 0; i < nfx; ++i) {
            int off = fs[i] - S;
            if (off < 0) off += p;
            if (off == 0) continue;
            if (off <= guard_k || (off >= mh - guard_k && off <= mh + 8)) return false;
        }
    }
    return true;
}

static bool attempt_reverse_kuhn(
    const PrimeTables &C, KuhnWorkspace &W, int ws, int M,
    const int *fh, int nf, const int *bt, int nb, int guard_k,
    std::vector<int> &out_ord
) {
    const int p = C.p, m = C.m, T = p - 6;
    if (!orphan_split_prefilter(p, M, fh, nf, bt, nb, guard_k)) return false;

    std::copy(W.orig_u.begin(), W.orig_u.begin() + M, W.pair_u.begin());
    std::fill(W.val_to_slot.begin(), W.val_to_slot.end(), -1);
    for (int k = 0; k < M; ++k) {
        int u = W.pair_u[k], v = 2 * m - u;
        W.pair_v[k] = v;
        W.val_to_slot[u] = k;
        W.val_to_slot[v] = k;
    }
    std::fill(W.countS.begin(), W.countS.end(), 0);
    int cur = 0;
    for (int h = 0; h < nf; ++h) {
        cur += fh[h];
        if (cur >= p) cur -= p;
        if (++W.countS[cur] >= 2) return false;
    }
    const int S = cur;
    for (int k = 0; k < M; ++k) {
        int sin = S - k;
        if (sin < 0) sin += p;
        W.s_in[k] = sin;
        int sev = sin - 1;
        if (sev < 0) sev += p;
        if (++W.countS[sev] >= 2) return false;
    }
    int ct = (S - M + p) % p;
    for (int b = 0; b < nb; ++b) {
        ct += bt[b];
        if (ct >= p) ct -= p;
        if (++W.countS[ct] >= 2) return false;
    }

    int bad[24], nbad = 0;
    for (int k = 0; k < M; ++k) {
        int so = W.s_in[k] + W.pair_u[k];
        if (so >= p) so -= p;
        W.s_odd[k] = so;
        if (++W.countS[so] >= 2) {
            if (nbad >= 24) return false;
            bad[nbad++] = k;
        }
    }
    std::sort(bad, bad + nbad, [M](int a, int b) {
        return std::min(a, M - 1 - a) > std::min(b, M - 1 - b);
    });

    int bholes[24], nbholes = 0;
    for (int r = 0; r < p; ++r) {
        if (W.countS[r] == 0) {
            if (nbholes >= 24) return false;
            bholes[nbholes++] = r;
        }
    }

    while (nbad > 0) {
        int kr = -1;
        while (nbad > 0) {
            int c = bad[--nbad];
            if (W.countS[W.s_odd[c]] >= 2) { kr = c; break; }
        }
        if (kr < 0) break;

        int u0 = W.pair_u[kr], v0 = 2 * m - u0;
        if (--W.countS[W.s_odd[kr]] == 0) {
            if (nbholes >= 24) return false;
            bholes[nbholes++] = W.s_odd[kr];
        }
        W.val_to_slot[u0] = -1;
        W.val_to_slot[v0] = -1;
        int wr = 0;
        for (int i = 0; i < nbholes; ++i) if (W.countS[bholes[i]] == 0) bholes[wr++] = bholes[i];
        nbholes = wr;

        int sf = W.s_in[kr] + v0;
        if (sf >= p) sf -= p;
        if (W.countS[sf] == 0) {
            W.pair_u[kr] = v0; W.pair_v[kr] = u0;
            W.val_to_slot[u0] = kr; W.val_to_slot[v0] = kr;
            W.s_odd[kr] = sf; W.countS[sf]++;
            continue;
        }

        W.bfs.clear();
        std::fill(W.slot_vis.begin(), W.slot_vis.begin() + M, 0);
        W.slot_vis[kr] = 1;
        for (int hi = 0; hi < nbholes; ++hi) {
            int H = bholes[hi];
            int ur = H - W.s_in[kr];
            if (ur < 0) ur += p;
            int r = W.val_to_slot[ur];
            if (r >= 0 && !W.slot_vis[r] && W.countS[W.s_odd[r]] == 1) {
                W.slot_vis[r] = 1;
                KuhnNode nd{r, r, kr, ur, -1, nbholes, {}};
                for (int q = 0; q < nbholes; ++q) nd.holes[q] = (q == hi) ? W.s_odd[r] : bholes[q];
                W.bfs.push_back(nd);
            }
        }

        int wn = -1, wu = -1;
        for (size_t qi = 0; qi < W.bfs.size(); ++qi) {
            const KuhnNode cur_nd = W.bfs[qi];
            int ke = cur_nd.empty_slot;
            for (int cu : {u0, v0}) {
                int se = W.s_in[ke] + cu;
                if (se >= p) se -= p;
                for (int hi = 0; hi < cur_nd.nh; ++hi) {
                    if (cur_nd.holes[hi] == se) { wn = int(qi); wu = cu; break; }
                }
                if (wn >= 0) break;
            }
            if (wn >= 0) break;

            for (int hi = 0; hi < cur_nd.nh; ++hi) {
                int H = cur_nd.holes[hi];
                int ur = H - W.s_in[ke];
                if (ur < 0) ur += p;
                int r = W.val_to_slot[ur];
                if (r >= 0 && !W.slot_vis[r] && W.countS[W.s_odd[r]] == 1) {
                    W.slot_vis[r] = 1;
                    KuhnNode nxt{r, r, ke, ur, int(qi), cur_nd.nh, {}};
                    for (int q = 0; q < cur_nd.nh; ++q) nxt.holes[q] = (q == hi) ? W.s_odd[r] : cur_nd.holes[q];
                    W.bfs.push_back(nxt);
                }
            }
        }

        if (wn < 0) return false;
        std::vector<int> ch;
        for (int c = wn; c >= 0; c = W.bfs[c].parent) ch.push_back(c);
        std::reverse(ch.begin(), ch.end());

        for (int ci : ch) {
            int src = W.bfs[ci].src_slot;
            if (--W.countS[W.s_odd[src]] == 0 && nbholes < 24) bholes[nbholes++] = W.s_odd[src];
        }
        for (int ci : ch) {
            const auto &nd = W.bfs[ci];
            int dst = nd.dst_slot, u = nd.placed_u, v = 2 * m - u;
            W.pair_u[dst] = u; W.pair_v[dst] = v;
            W.val_to_slot[u] = dst; W.val_to_slot[v] = dst;
            int ns = W.s_in[dst] + u;
            if (ns >= p) ns -= p;
            W.s_odd[dst] = ns; W.countS[ns]++;
        }
        int kf = W.bfs[wn].empty_slot, vf = 2 * m - wu;
        W.pair_u[kf] = wu; W.pair_v[kf] = vf;
        W.val_to_slot[wu] = kf; W.val_to_slot[vf] = kf;
        int nsf = W.s_in[kf] + wu;
        if (nsf >= p) nsf -= p;
        W.s_odd[kf] = nsf; W.countS[nsf]++;
    }

    out_ord.clear();
    out_ord.reserve(T);
    for (int h = 0; h < nf; ++h) out_ord.push_back(int((int64_t(fh[h]) * ws) % p));
    for (int k = 0; k < M; ++k) {
        out_ord.push_back(int((int64_t(W.pair_u[k]) * ws) % p));
        out_ord.push_back(int((int64_t(W.pair_v[k]) * ws) % p));
    }
    for (int b = 0; b < nb; ++b) out_ord.push_back(int((int64_t(bt[b]) * ws) % p));
    return int(out_ord.size()) == T;
}

static bool solve_t6_tuple(const PrimeTables &C, const std::array<int, 5> &B, std::vector<int> &out_ord, int &used_stride_class) {
    const int p = C.p, m = C.m, T = p - 6;
    if (p == 7) {
        for (int x = 1; x < 7; ++x) {
            if (std::find(B.begin(), B.end(), x) == B.end()) {
                out_ord = {x};
                used_stride_class = 0;
                return true;
            }
        }
        return false;
    }

    thread_local KuhnWorkspace W;
    W.ensure(p);

    // 20 closed-form rational strides:
    //   0..9  : 10 pair-collapse strides -(B[i] + B[j]) / 2 mod p
    //   10..14: 5 m-anchor parity strides p - B[i]
    //   15..19: 5 (2m)-anchor parity strides (p - B[i]) / 2 mod p
    int ds20[20], nd = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j)
            ds20[nd++] = mod_norm(-int64_t(B[i] + B[j]) * C.inv2, p);
    for (int i = 0; i < 5; ++i) ds20[10 + i] = p - B[i];
    for (int i = 0; i < 5; ++i) ds20[15 + i] = int((int64_t(p - B[i]) * C.inv2) % p);

    int n_guards = (p > 512) ? 3 : 1;
    int guards[3] = {(p > 512) ? (m / 6) : 0, m / 32, 0};
    int orphans[12];

    for (int gi = 0; gi < n_guards; ++gi) {
        int gk = guards[gi];
        for (int di = 0; di < 20; ++di) {
            int d = ds20[di];
            if (d <= 0 || d >= p) continue;
            int ws = (2 * d) % p, s_inv = C.inv[ws];
            int ys[5];
            for (int q = 0; q < 5; ++q) {
                ys[q] = int((int64_t(B[q]) * s_inv) % p);
                W.forb_y[ys[q]] = 1;
            }
            int H = 0, M = 0;
            if (!W.forb_y[m]) orphans[H++] = m;
            for (int r = 1; r <= m - 1; ++r) {
                int u = C.elemL[2 * r - 1], v = C.elemL[2 * r];
                if (!W.forb_y[u] && !W.forb_y[v]) W.orig_u[M++] = u;
                else if (!W.forb_y[u]) orphans[H++] = u;
                else if (!W.forb_y[v]) orphans[H++] = v;
            }
            if (!W.forb_y[2 * m]) orphans[H++] = 2 * m;
            for (int q = 0; q < 5; ++q) W.forb_y[ys[q]] = 0;
            if (2 * M + H != T) continue;

            std::sort(orphans, orphans + H);
            do {
                for (int nf = 0; nf <= H; ++nf) {
                    if (attempt_reverse_kuhn(C, W, ws, M, orphans, nf, orphans + nf, H - nf, gk, out_ord)) {
                        if (independent_verify_ordering(p, B, out_ord)) {
                            used_stride_class = (di < 10) ? 0 : 1;
                            return true;
                        }
                    }
                }
            } while (std::next_permutation(orphans, orphans + H));
        }
    }

    // Deterministic Golden-Ratio fallback strides for very large p (e.g. p = 65,521)
    int gstep = int((int64_t(p) * 618033988ULL / 1000000000ULL)) | 1;
    while (gstep <= 1 || (p % gstep == 0)) ++gstep;
    int max_k = std::min(p - 1, 32);
    int gk_tail = (p > 512) ? (m / 12) : 0;
    for (int k = 1; k <= max_k; ++k) {
        int d = int((int64_t(k) * gstep) % (p - 1)) + 1;
        int ws = (2 * d) % p, s_inv = C.inv[ws];
        int ys[5];
        for (int q = 0; q < 5; ++q) {
            ys[q] = int((int64_t(B[q]) * s_inv) % p);
            W.forb_y[ys[q]] = 1;
        }
        int H = 0, M = 0;
        if (!W.forb_y[m]) orphans[H++] = m;
        for (int r = 1; r <= m - 1; ++r) {
            int u = C.elemL[2 * r - 1], v = C.elemL[2 * r];
            if (!W.forb_y[u] && !W.forb_y[v]) W.orig_u[M++] = u;
            else if (!W.forb_y[u]) orphans[H++] = u;
            else if (!W.forb_y[v]) orphans[H++] = v;
        }
        if (!W.forb_y[2 * m]) orphans[H++] = 2 * m;
        for (int q = 0; q < 5; ++q) W.forb_y[ys[q]] = 0;
        if (2 * M + H != T) continue;

        uint64_t rseed = 0x9e3779b97f4a7c15ULL ^ uint64_t(k);
        for (int tr = 0; tr < 96; ++tr) {
            for (int i = H - 1; i > 0; --i) {
                rseed ^= rseed << 13; rseed ^= rseed >> 7; rseed ^= rseed << 17;
                std::swap(orphans[i], orphans[rseed % uint64_t(i + 1)]);
            }
            for (int nf = 0; nf <= H; ++nf) {
                if (attempt_reverse_kuhn(C, W, ws, M, orphans, nf, orphans + nf, H - nf, gk_tail, out_ord)) {
                    if (independent_verify_ordering(p, B, out_ord)) {
                        used_stride_class = 2;
                        return true;
                    }
                }
            }
        }
    }
    return false;
}

// Canonical multiplicative orbit check: B = {1, u, v, w, z} (1 < u < v < w < z < p)
// is the lexicographically smallest sorted 5-tuple in its F_p^x scaling orbit.
// Returns orbit size ((p - 1) / stabilizer_size) if B is canonical, or 0 otherwise.
static int canonical_orbit_size(const PrimeTables &C, const std::array<int, 5> &B) {
    const int p = C.p;
    int stab = 0;
    for (int idx = 0; idx < 5; ++idx) {
        int s_inv = C.inv[B[idx]];
        std::array<int, 5> img;
        for (int j = 0; j < 5; ++j) img[j] = int((int64_t(B[j]) * s_inv) % p);
        std::sort(img.begin(), img.end());
        if (img < B) return 0;
        if (img == B) ++stab;
    }
    return (p - 1) / stab;
}

static uint64_t binom_u64(int n, int k) {
    if (k < 0 || k > n) return 0;
    __uint128_t res = 1;
    for (int i = 1; i <= k; ++i) {
        res = (res * uint64_t(n - k + i)) / uint64_t(i);
    }
    return uint64_t(res);
}

static bool sweep_prime_exhaustive(int p, unsigned num_threads) {
    PrimeTables C(p);
    auto t0 = std::chrono::steady_clock::now();

    std::atomic<int> next_u{2};
    std::atomic<uint64_t> total_orbits{0};
    std::atomic<uint64_t> total_subsets{0};
    std::atomic<uint64_t> solved_pair{0};
    std::atomic<uint64_t> solved_parity{0};
    std::atomic<uint64_t> solved_golden{0};
    std::atomic<uint64_t> uncovered{0};

    auto worker = [&]() {
        std::vector<int> ord;
        while (true) {
            int u = next_u.fetch_add(1);
            if (u > p - 4) break;
            uint64_t loc_orb = 0, loc_sub = 0, loc_pair = 0, loc_par = 0, loc_gold = 0, loc_unc = 0;
            for (int v = u + 1; v <= p - 3; ++v) {
                for (int w = v + 1; w <= p - 2; ++w) {
                    for (int z = w + 1; z <= p - 1; ++z) {
                        std::array<int, 5> B = {1, u, v, w, z};
                        int orb_sz = canonical_orbit_size(C, B);
                        if (orb_sz == 0) continue;
                        ++loc_orb;
                        loc_sub += uint64_t(orb_sz);
                        int sc = -1;
                        if (solve_t6_tuple(C, B, ord, sc)) {
                            if (sc == 0) ++loc_pair;
                            else if (sc == 1) ++loc_par;
                            else ++loc_gold;
                        } else {
                            ++loc_unc;
                        }
                    }
                }
            }
            total_orbits += loc_orb;
            total_subsets += loc_sub;
            solved_pair += loc_pair;
            solved_parity += loc_par;
            solved_golden += loc_gold;
            uncovered += loc_unc;
        }
    };

    std::vector<std::thread> pool;
    for (unsigned ti = 0; ti < num_threads; ++ti) pool.emplace_back(worker);
    for (auto &th : pool) th.join();

    uint64_t expected_subsets = binom_u64(p - 1, 5);
    uint64_t expected_orbits = ((p - 1) % 5 == 0)
        ? ((expected_subsets - uint64_t(p - 1) / 5) / uint64_t(p - 1) + 1)
        : (expected_subsets / uint64_t(p - 1));
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    bool ok = (uncovered.load() == 0) &&
              (total_subsets.load() == expected_subsets) &&
              (total_orbits.load() == expected_orbits);

    std::printf(
        "[%s] p=%3d (|A|=%3d): orbits=%10llu (exp %10llu) | subsets=%13llu (exp %13llu) | pair=%llu parity=%llu golden=%llu | uncovered=%llu | %.3fs\n",
        ok ? "VERIFIED" : "FAILED",
        p, p - 6,
        (unsigned long long)total_orbits.load(),
        (unsigned long long)expected_orbits,
        (unsigned long long)total_subsets.load(),
        (unsigned long long)expected_subsets,
        (unsigned long long)solved_pair.load(),
        (unsigned long long)solved_parity.load(),
        (unsigned long long)solved_golden.load(),
        (unsigned long long)uncovered.load(),
        secs
    );
    std::fflush(stdout);
    return ok;
}

static bool run_self_test() {
    std::puts("=== Running Planted Negative-Control & Small-Prime Self-Tests ===");
    PrimeTables C11(11);
    std::array<int, 5> B11 = {1, 2, 3, 5, 7};
    std::vector<int> ord;
    int sc = -1;
    if (!solve_t6_tuple(C11, B11, ord, sc) || !independent_verify_ordering(11, B11, ord)) {
        std::puts("[FAIL] Valid p=11 test tuple failed!");
        return false;
    }
    // Control 1: Wrong length
    auto bad_len = ord;
    bad_len.pop_back();
    if (independent_verify_ordering(11, B11, bad_len)) {
        std::puts("[FAIL] Negative control 1 (wrong length) was falsely accepted!");
        return false;
    }
    // Control 2: Contains omitted element
    auto bad_omitted = ord;
    bad_omitted[0] = B11[0];
    if (independent_verify_ordering(11, B11, bad_omitted)) {
        std::puts("[FAIL] Negative control 2 (forbidden element) was falsely accepted!");
        return false;
    }
    // Control 3: Duplicate element
    auto bad_dup_elem = ord;
    bad_dup_elem[1] = bad_dup_elem[0];
    if (independent_verify_ordering(11, B11, bad_dup_elem)) {
        std::puts("[FAIL] Negative control 3 (duplicate element) was falsely accepted!");
        return false;
    }
    // Control 4: Duplicate partial sum on a permutation of A = {1, 3, 4, 5, 9} mod 11:
    // [1, 3, 7] -> take A = F_11^x \ {2, 6, 7, 8, 10} = {1, 3, 4, 5, 9}:
    // ordering [3, 4, 5, 9, 1] has prefix sums [3, 7, 1, 10, 0] (valid), whereas
    // ordering [1, 3, 9, 4, 5] has prefix sums [1, 4, 2, 6, 0] (valid), whereas
    // ordering [3, 1, 9, 2?] -> let's pick [4, 3, 9, 5, 1]: sums [4, 7, 5, 10, 0];
    // [5, 3, 9, 4, 1]: sums [5, 8, 6, 10, 0]; [1, 9, 3, 5, 4]: sums [1, 10, 2, 7, 0];
    // For A = F_13^x \ {2, 5, 6, 7, 8} = {1, 3, 4, 9, 10, 11, 12}: [1, 3, 10, 4, 9, 11, 12] has sums [1, 4, 1, ...] (s_1 == s_3 == 1 mod 13!)
    std::array<int, 5> B13 = {2, 5, 6, 7, 8};
    std::vector<int> bad_dup_sum = {1, 3, 10, 4, 9, 11, 12};
    if (independent_verify_ordering(13, B13, bad_dup_sum)) {
        std::puts("[FAIL] Negative control 4 (duplicate partial sum s_1 == s_3 == 1 mod 13) was falsely accepted!");
        return false;
    }
    std::puts("[PASS] 4/4 planted negative controls rejected.");

    unsigned nth = std::max(1u, std::thread::hardware_concurrency());
    for (int p : {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}) {
        if (!sweep_prime_exhaustive(p, nth)) return false;
    }
    std::puts("=== ALL SELF-TESTS & EXHAUSTIVE p <= 53 CHECKS PASSED ===");
    return true;
}

int main(int argc, char **argv) {
    unsigned nth = std::max(1u, std::thread::hardware_concurrency());
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) {
            nth = unsigned(std::max(1, std::atoi(argv[++i])));
        } else if (arg == "--self-test") {
            return run_self_test() ? 0 : 1;
        } else if (arg == "--p" && i + 1 < argc) {
            int p = std::atoi(argv[++i]);
            if (!is_prime(p) || p < 7) {
                std::fprintf(stderr, "Error: p=%d must be prime >= 7\n", p);
                return 1;
            }
            return sweep_prime_exhaustive(p, nth) ? 0 : 1;
        } else if (arg == "--p-range" && i + 2 < argc) {
            int p_lo = std::atoi(argv[++i]);
            int p_hi = std::atoi(argv[++i]);
            for (int p = p_lo; p <= p_hi; ++p) {
                if (!is_prime(p) || p < 7) continue;
                if (!sweep_prime_exhaustive(p, nth)) return 1;
            }
            return 0;
        } else if (arg == "--wind-tunnel" && i + 2 < argc) {
            int p = std::atoi(argv[++i]);
            int samples = std::atoi(argv[++i]);
            PrimeTables C(p);
            std::mt19937_64 rng(20261225ULL);
            std::vector<int> ord;
            int solved = 0;
            auto t0 = std::chrono::steady_clock::now();
            for (int s = 0; s < samples; ++s) {
                std::array<int, 5> B = {1, 0, 0, 0, 0};
                for (int k = 1; k < 5; ) {
                    int x = int(rng() % uint64_t(p - 2)) + 2;
                    bool dup = false;
                    for (int j = 0; j < k; ++j) if (B[j] == x) dup = true;
                    if (!dup) B[k++] = x;
                }
                std::sort(B.begin(), B.end());
                int sc = -1;
                if (solve_t6_tuple(C, B, ord, sc)) ++solved;
            }
            double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            std::printf("[WIND-TUNNEL] p=%d: %d / %d solved (%.6f%%) in %.3fs\n",
                        p, solved, samples, 100.0 * double(solved) / double(samples), secs);
            return (solved == samples) ? 0 : 1;
        }
    }
    std::puts("Usage: reverse_kuhn_t6_verifier [--self-test] [--p <prime>] [--p-range <lo> <hi>] [--wind-tunnel <prime> <samples>] [--threads <N>]");
    return 0;
}
