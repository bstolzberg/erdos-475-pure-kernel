// =============================================================================
// Generalized Reverse-Kuhn Constant-Sum (-1) Pair & Mid-Spine Splicing Verifier
// for Erdos Problem #475 (|A| = p - 1 - k, k = 5 .. 20 Omitted Nonzero Residues)
// Author: Bob Stolzberg (2026, Apache-2.0)
//
// Pure-mathematics standalone generator and independent from-scratch verifier:
//   1. Exhaustively enumerates canonical multiplicative Burnside orbits of
//      k-element omitted sets B subset F_p^x, asserting exact __int128 Burnside
//      orbit-sum identities sum(nm) == C(p - 2, k - 1) and sum(|Orb|) == C(p - 1, k).
//   2. Constructs explicit valid orderings of A = F_p^x \ B using Constant-Sum
//      (-1 mod p) pair decomposition on L(p), Reverse-Kuhn hole-conserving BFS
//      (matching M odd-step sums into M + k + 1 unlocked residues), and Mid-Spine
//      Half-Period Splicing (resolving the sum(B) == 0 mod p and symmetric B = -B
//      hyperplanes across all even and odd k) over closed-form rational strides.
//   3. Independently verifies constructed orderings from scratch via a separate
//      checker (length == p - 1 - k, 0-exclusion, disjointness from B, element
//      uniqueness, and pairwise distinctness of all nonempty partial sums mod p).
//   4. Includes --self-test with 5 planted corrupted orderings that MUST fail,
//      16-bit mirror-symmetric B = -B stress checks at p = 65,521 (k = 6..12),
//      and exhaustive small-prime sweeps across k = 6 .. 12.
//
// Compile:
//   c++ -O3 -std=c++17 -pthread cpp/reverse_kuhn_general_k_verifier.cpp -o reverse_kuhn_general_k_verifier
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
#include <mutex>
#include <random>
#include <string>
#include <thread>
#include <vector>

static constexpr int MAX_K = 20;
static constexpr int MAX_ORPHANS = 32;
static constexpr int MAX_HOLES = 64;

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

static int smallest_primitive_root(int p) {
    if (p <= 2) return 1;
    int phi = p - 1;
    int factors[16];
    int nf = 0;
    int tmp = phi;
    for (int d = 2; int64_t(d) * d <= tmp; ++d) {
        if (tmp % d == 0) {
            factors[nf++] = d;
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) factors[nf++] = tmp;
    for (int g = 2; g < p; ++g) {
        bool ok = true;
        for (int i = 0; i < nf; ++i) {
            if (mod_pow(g, phi / factors[i], p) == 1) { ok = false; break; }
        }
        if (ok) return g;
    }
    return 2;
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

static inline void sort_small(int *arr, int n) {
    for (int i = 1; i < n; ++i) {
        int key = arr[i];
        int j = i - 1;
        while (j >= 0 && arr[j] > key) {
            arr[j + 1] = arr[j];
            --j;
        }
        arr[j + 1] = key;
    }
}

struct PrimeTables {
    int p = 0;
    int m = 0;
    int a = 0;
    int inv2 = 0;
    int inv4 = 0;
    int g0 = 2;
    std::vector<int> inv;
    std::vector<int> elemL;

    explicit PrimeTables(int prime) : p(prime), m((prime - 1) / 2), a(m / 2),
        inv2((prime + 1) / 2), inv4(int((int64_t(inv2) * inv2) % prime)),
        g0(smallest_primitive_root(prime)), inv(prime, 0), elemL(prime - 1, 0) {
        if (p > 1) inv[1] = 1;
        for (int x = 2; x < p; ++x) {
            inv[x] = int((int64_t(p - p / x) * inv[p % x]) % p);
        }
        for (int i = 0; i < p - 1; ++i) {
            elemL[i] = elem_nat(m, i);
        }
    }
};

// =============================================================================
// Completely Independent From-Scratch Definition Verifier
// Checks: |ord| == p - 1 - k, elements in F_p^x \ B without duplicates, and
// all nonempty partial sums S_1, ..., S_{|A|} pairwise distinct modulo p.
// =============================================================================

static bool independent_verify_ordering(
    int p,
    const int *B,
    int k,
    const std::vector<int> &ord
) {
    const int expected_len = p - 1 - k;
    if (expected_len < 0 || int(ord.size()) != expected_len) return false;
    std::vector<uint8_t> is_omitted(p, 0);
    for (int i = 0; i < k; ++i) {
        if (B[i] <= 0 || B[i] >= p || is_omitted[B[i]]) return false;
        is_omitted[B[i]] = 1;
    }
    std::vector<uint8_t> seen_elem(p, 0);
    std::vector<uint8_t> seen_sum(p, 0);
    int running_sum = 0;
    for (int x : ord) {
        if (x <= 0 || x >= p) return false;
        if (is_omitted[x]) return false;
        if (seen_elem[x]) return false;
        seen_elem[x] = 1;
        running_sum += x;
        if (running_sum >= p) running_sum -= p;
        if (seen_sum[running_sum]) return false;
        seen_sum[running_sum] = 1;
    }
    return true;
}

// =============================================================================
// Reverse-Kuhn Constant-Sum (-1) Pair & Mid-Spine Splicing Solver
// =============================================================================

struct KuhnNode {
    int empty_slot;
    int src_slot;
    int dst_slot;
    int placed_u;
    int parent;
    int nh;
    int holes[MAX_HOLES];
};

struct SolverScratch {
    int cap_p = 0;
    std::vector<uint8_t> forb_val, slot_vis;
    std::vector<int> pair_u, pair_v, orig_u, s_in, s_odd, val_to_slot, countS;
    std::vector<uint32_t> verE, verS, stride_seen;
    uint32_t stamp = 1;
    uint32_t stride_stamp = 1;
    std::vector<KuhnNode> bfs;

    void ensure(int p) {
        if (cap_p == p) return;
        cap_p = p;
        int mh = (p - 1) / 2;
        forb_val.assign(p, 0);
        slot_vis.assign(mh + 4, 0);
        pair_u.assign(mh + 4, 0);
        pair_v.assign(mh + 4, 0);
        orig_u.assign(mh + 4, 0);
        s_in.assign(mh + 4, 0);
        s_odd.assign(mh + 4, 0);
        val_to_slot.assign(p, -1);
        countS.assign(p, 0);
        verE.assign(p, 0);
        verS.assign(p, 0);
        stride_seen.assign(p, 0);
        stamp = 1;
        stride_stamp = 1;
        bfs.reserve(mh + 32);
    }

    inline uint32_t next_stamp() {
        if (++stamp == 0) {
            std::fill(verE.begin(), verE.end(), 0);
            std::fill(verS.begin(), verS.end(), 0);
            stamp = 1;
        }
        return stamp;
    }

    inline uint32_t next_stride_stamp() {
        if (++stride_stamp == 0) {
            std::fill(stride_seen.begin(), stride_seen.end(), 0);
            stride_stamp = 1;
        }
        return stride_stamp;
    }
};

static inline bool split_prefilter_single_spine(
    int p, int M, const int *fh, int nf, const int *bt, int nb, int gk
) {
    int fs[MAX_ORPHANS];
    int nfx = 0;
    int cur = 0;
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
    if (gk > 0) {
        int mh = (p - 1) / 2;
        for (int i = 0; i < nfx; ++i) {
            int off = fs[i] - S;
            if (off < 0) off += p;
            if (off == 0) continue;
            if (off <= gk || (off >= mh - gk && off <= mh + MAX_K + 4)) return false;
        }
    }
    return true;
}

static bool attempt_reverse_kuhn(
    const PrimeTables &C,
    SolverScratch &W,
    int k_omit,
    int ws,
    int M,
    const int *fh,
    int nf,
    const int *bt,
    int nb,
    int gk,
    bool materialize_ord,
    std::vector<int> &out_ord,
    int r_mid = -1,
    int w_mid = 0
) {
    const int p = C.p;
    const int m = C.m;
    const int T = p - 1 - k_omit;
    if (r_mid < 0 && !split_prefilter_single_spine(p, M, fh, nf, bt, nb, gk)) return false;

    if (M > 0) {
        std::copy(W.orig_u.begin(), W.orig_u.begin() + M, W.pair_u.begin());
    }
    std::fill(W.val_to_slot.begin(), W.val_to_slot.end(), -1);
    for (int slot = 0; slot < M; ++slot) {
        int u = W.pair_u[slot];
        int v = 2 * m - u;
        W.pair_v[slot] = v;
        W.val_to_slot[u] = slot;
        W.val_to_slot[v] = slot;
    }

    std::fill(W.countS.begin(), W.countS.end(), 0);
    int cur = 0;
    for (int h = 0; h < nf; ++h) {
        cur += fh[h];
        if (cur >= p) cur -= p;
        if (++W.countS[cur] >= 2) return false;
    }
    const int S = cur;
    int ct = 0;
    if (r_mid < 0) {
        for (int slot = 0; slot < M; ++slot) {
            int sin = S - slot;
            if (sin < 0) sin += p;
            W.s_in[slot] = sin;
            int sev = sin - 1;
            if (sev < 0) sev += p;
            if (++W.countS[sev] >= 2) return false;
        }
        ct = (S - M) % p;
        if (ct < 0) ct += p;
    } else {
        for (int slot = 0; slot < r_mid; ++slot) {
            int sin = S - slot;
            if (sin < 0) sin += p;
            W.s_in[slot] = sin;
            int sev = sin - 1;
            if (sev < 0) sev += p;
            if (++W.countS[sev] >= 2) return false;
        }
        int smid = mod_norm(int64_t(S) - r_mid + w_mid, p);
        if (++W.countS[smid] >= 2) return false;
        for (int slot = r_mid; slot < M; ++slot) {
            int sin = smid - (slot - r_mid);
            if (sin < 0) sin += p;
            W.s_in[slot] = sin;
            int sev = sin - 1;
            if (sev < 0) sev += p;
            if (++W.countS[sev] >= 2) return false;
        }
        ct = mod_norm(int64_t(smid) - (M - r_mid), p);
    }
    for (int b = 0; b < nb; ++b) {
        ct += bt[b];
        if (ct >= p) ct -= p;
        if (++W.countS[ct] >= 2) return false;
    }

    int bad[MAX_HOLES];
    int nbad = 0;
    for (int slot = 0; slot < M; ++slot) {
        int so = W.s_in[slot] + W.pair_u[slot];
        if (so >= p) so -= p;
        W.s_odd[slot] = so;
        if (++W.countS[so] >= 2) {
            if (nbad >= MAX_HOLES) return false;
            bad[nbad++] = slot;
        }
    }
    if (r_mid < 0) {
        std::sort(bad, bad + nbad, [M](int a, int b) {
            return std::min(a, M - 1 - a) > std::min(b, M - 1 - b);
        });
    } else {
        std::sort(bad, bad + nbad, [r_mid](int a, int b) {
            return std::abs(a - r_mid) > std::abs(b - r_mid);
        });
    }

    int bholes[MAX_HOLES];
    int nbholes = 0;
    for (int r = 0; r < p; ++r) {
        if (W.countS[r] == 0) {
            if (nbholes >= MAX_HOLES) return false;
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

        int u0 = W.pair_u[kr];
        int v0 = 2 * m - u0;
        if (--W.countS[W.s_odd[kr]] == 0) {
            if (nbholes >= MAX_HOLES) return false;
            bholes[nbholes++] = W.s_odd[kr];
        }
        W.val_to_slot[u0] = -1;
        W.val_to_slot[v0] = -1;

        int wr = 0;
        for (int i = 0; i < nbholes; ++i) {
            if (W.countS[bholes[i]] == 0) bholes[wr++] = bholes[i];
        }
        nbholes = wr;
        if (nbholes > MAX_HOLES) return false;

        int sf = W.s_in[kr] + v0;
        if (sf >= p) sf -= p;
        if (W.countS[sf] == 0) {
            W.pair_u[kr] = v0;
            W.pair_v[kr] = u0;
            W.val_to_slot[u0] = kr;
            W.val_to_slot[v0] = kr;
            W.s_odd[kr] = sf;
            W.countS[sf]++;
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
                KuhnNode nd{};
                nd.empty_slot = r;
                nd.src_slot = r;
                nd.dst_slot = kr;
                nd.placed_u = ur;
                nd.parent = -1;
                nd.nh = nbholes;
                for (int q = 0; q < nbholes; ++q) {
                    nd.holes[q] = (q == hi) ? W.s_odd[r] : bholes[q];
                }
                W.bfs.push_back(nd);
            }
        }

        int wn = -1;
        int wu = -1;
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
                    KuhnNode nxt{};
                    nxt.empty_slot = r;
                    nxt.src_slot = r;
                    nxt.dst_slot = ke;
                    nxt.placed_u = ur;
                    nxt.parent = int(qi);
                    nxt.nh = cur_nd.nh;
                    for (int q = 0; q < cur_nd.nh; ++q) {
                        nxt.holes[q] = (q == hi) ? W.s_odd[r] : cur_nd.holes[q];
                    }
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
            if (--W.countS[W.s_odd[src]] == 0 && nbholes < MAX_HOLES) {
                bholes[nbholes++] = W.s_odd[src];
            }
        }
        for (int ci : ch) {
            const auto &nd = W.bfs[ci];
            int dst = nd.dst_slot;
            int u = nd.placed_u;
            int v = 2 * m - u;
            W.pair_u[dst] = u;
            W.pair_v[dst] = v;
            W.val_to_slot[u] = dst;
            W.val_to_slot[v] = dst;
            int ns = W.s_in[dst] + u;
            if (ns >= p) ns -= p;
            W.s_odd[dst] = ns;
            W.countS[ns]++;
        }
        int kf = W.bfs[wn].empty_slot;
        int vf = 2 * m - wu;
        W.pair_u[kf] = wu;
        W.pair_v[kf] = vf;
        W.val_to_slot[wu] = kf;
        W.val_to_slot[vf] = kf;
        int nsf = W.s_in[kf] + wu;
        if (nsf >= p) nsf -= p;
        W.s_odd[kf] = nsf;
        W.countS[nsf]++;
    }

    uint32_t vst = W.next_stamp();
    int csum = 0;
    int cnt = 0;
    if (materialize_ord) {
        out_ord.clear();
        out_ord.reserve(T);
    }
    auto emit_x = [&](int y) -> bool {
        int x = int((int64_t(y) * ws) % p);
        if (x <= 0 || x >= p || W.forb_val[x] || W.verE[x] == vst) return false;
        W.verE[x] = vst;
        csum += x;
        if (csum >= p) csum -= p;
        if (W.verS[csum] == vst) return false;
        W.verS[csum] = vst;
        if (materialize_ord) out_ord.push_back(x);
        ++cnt;
        return true;
    };
    for (int h = 0; h < nf; ++h) if (!emit_x(fh[h])) return false;
    for (int slot = 0; slot < M; ++slot) {
        if (slot == r_mid && w_mid > 0 && !emit_x(w_mid)) return false;
        if (!emit_x(W.pair_u[slot]) || !emit_x(W.pair_v[slot])) return false;
    }
    if (r_mid == M && w_mid > 0 && !emit_x(w_mid)) return false;
    for (int b = 0; b < nb; ++b) if (!emit_x(bt[b])) return false;
    return cnt == T;
}

static bool search_single_spine_splits(
    const PrimeTables &C,
    SolverScratch &W,
    int k_omit,
    int ws,
    int M,
    const int *orphans,
    int H,
    int gk,
    int rot_offset,
    int max_kuhn_calls,
    bool materialize_ord,
    std::vector<int> &out_ord
) {
    const int p = C.p;
    const int mh = C.m;
    if (H == 0) {
        return attempt_reverse_kuhn(C, W, k_omit, ws, M, nullptr, 0, nullptr, 0, gk, materialize_ord, out_ord);
    }

    int ord_orph[MAX_ORPHANS];
    for (int i = 0; i < H; ++i) ord_orph[i] = orphans[(i + rot_offset) % H];

    int fh[MAX_ORPHANS], bt[MAX_ORPHANS], offs[MAX_ORPHANS];
    uint32_t used_mask = 0;
    int kuhn_calls = 0;

    auto off_ok = [&](int off, int noff, bool has_S_zero) -> bool {
        if (has_S_zero && off == 0) return false;
        if (M > 0 && off >= p - M) return false;
        for (int i = 0; i < noff; ++i) if (offs[i] == off) return false;
        if (gk > 0 && off != 0) {
            if (off <= gk || (off >= mh - gk && off <= mh + MAX_K + 4)) return false;
        }
        return true;
    };

    int nf_order[MAX_ORPHANS + 1];
    int nnf = 0;
    auto push_nf = [&](int v) {
        if (v < 0 || v > H) return;
        for (int i = 0; i < nnf; ++i) if (nf_order[i] == v) return;
        nf_order[nnf++] = v;
    };
    int center = std::min(H, std::max(1, (H + 1) / 2));
    push_nf(H);
    push_nf(center);
    push_nf(0);
    push_nf(H - 1);
    push_nf(1);
    for (int d = 1; d <= H; ++d) { push_nf(center + d); push_nf(center - d); }

    const int per_nf_cap = (max_kuhn_calls > 0) ? 1 : 0;
    const int max_tree_nodes = (H <= 7) ? 0 : 2048;

    for (int nfi = 0; nfi < nnf; ++nfi) {
        if (max_kuhn_calls > 0 && kuhn_calls >= max_kuhn_calls) break;
        int nf_calls = 0, tree_nodes = 0;
        const int nf = nf_order[nfi];
        const int nb = H - nf;
        const bool has_S = (nf > 0);
        const int need_hdr_suf = (nf > 0) ? (nf - 1) : 0;

        auto build_bt = [&](auto &self_bt, int b_idx, int tail_pref, int noff) -> bool {
            if (max_tree_nodes > 0 && ++tree_nodes > max_tree_nodes) return false;
            if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
            if (b_idx == nb) {
                if (nf > 0) {
                    int rem_idx = -1;
                    for (int i = 0; i < H; ++i) if (!((used_mask >> i) & 1U)) { rem_idx = i; break; }
                    if (rem_idx < 0) return false;
                    fh[0] = ord_orph[rem_idx];
                }
                ++kuhn_calls;
                ++nf_calls;
                return attempt_reverse_kuhn(C, W, k_omit, ws, M, fh, nf, bt, nb, gk, materialize_ord, out_ord);
            }
            for (int i = 0; i < H; ++i) {
                if ((used_mask >> i) & 1U) continue;
                int val = ord_orph[i];
                int npref = tail_pref + val;
                if (npref >= p) npref -= p;
                int off = npref - M;
                if (off < 0) off += p;
                if (!off_ok(off, noff, has_S)) continue;
                used_mask |= (1U << i);
                bt[b_idx] = val;
                offs[noff] = off;
                if (self_bt(self_bt, b_idx + 1, npref, noff + 1)) return true;
                used_mask &= ~(1U << i);
                if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
            }
            return false;
        };

        auto build_hdr_suf = [&](auto &self_hdr, int placed_suf, int suff_sum, int noff) -> bool {
            if (max_tree_nodes > 0 && ++tree_nodes > max_tree_nodes) return false;
            if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
            if (placed_suf == need_hdr_suf) return build_bt(build_bt, 0, 0, noff);
            int target_pos = nf - 1 - placed_suf;
            for (int i = 0; i < H; ++i) {
                if ((used_mask >> i) & 1U) continue;
                int val = ord_orph[i];
                int nsuff = suff_sum + val;
                if (nsuff >= p) nsuff -= p;
                int off = (nsuff == 0) ? 0 : (p - nsuff);
                if (!off_ok(off, noff, true)) continue;
                used_mask |= (1U << i);
                fh[target_pos] = val;
                offs[noff] = off;
                if (self_hdr(self_hdr, placed_suf + 1, nsuff, noff + 1)) return true;
                used_mask &= ~(1U << i);
                if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
            }
            return false;
        };

        used_mask = 0;
        if (build_hdr_suf(build_hdr_suf, 0, 0, 0)) return true;
    }
    return false;
}

static bool search_midsplice_splits(
    const PrimeTables &C,
    SolverScratch &W,
    int k_omit,
    int ws,
    const int *z1,
    int M1,
    const int *z2,
    int M2,
    const int *orphans,
    int H,
    int gk_mid,
    int rot_offset,
    int max_kuhn_calls,
    bool materialize_ord,
    std::vector<int> &out_ord
) {
    const int p = C.p;
    const int mh = C.m;
    const int M = M1 + M2;
    if (H < 1 || M1 < 1 || M2 < 1) return false;

    for (int i = 0; i < M2; ++i) W.orig_u[i] = z2[i];
    for (int i = 0; i < M1; ++i) W.orig_u[M2 + i] = z1[i];
    const int r_mid = M2;

    int cand_idx[2] = {-1, -1};
    for (int i = 0; i < H; ++i) {
        int dist = std::abs(orphans[i] - mh);
        if (cand_idx[0] < 0 || dist < std::abs(orphans[cand_idx[0]] - mh)) {
            cand_idx[1] = cand_idx[0];
            cand_idx[0] = i;
        } else if (cand_idx[1] < 0 || dist < std::abs(orphans[cand_idx[1]] - mh)) {
            cand_idx[1] = i;
        }
    }

    for (int ci = 0; ci < 2; ++ci) {
        int mid_i = cand_idx[ci];
        if (mid_i < 0) continue;
        int w_mid = orphans[mid_i];
        if (ci == 1 && std::abs(w_mid - mh) > mh / 3 + 4) continue;

        int rem[MAX_ORPHANS];
        int H1 = 0;
        for (int i = 0; i < H; ++i) if (i != mid_i) rem[H1++] = orphans[i];
        if (H1 == 0) {
            if (attempt_reverse_kuhn(C, W, k_omit, ws, M, nullptr, 0, nullptr, 0, 0,
                    materialize_ord, out_ord, r_mid, w_mid))
                return true;
            continue;
        }

        int ord_orph[MAX_ORPHANS];
        for (int i = 0; i < H1; ++i) ord_orph[i] = rem[(i + rot_offset) % H1];

        const int sp1_lo = p - M2;
        const int sp2_lo = mod_norm(int64_t(w_mid) - M, p);
        const int sp2_hi = mod_norm(int64_t(w_mid) - M2, p);

        int fh[MAX_ORPHANS], bt[MAX_ORPHANS], offs[MAX_ORPHANS];
        uint32_t used_mask = 0;
        int kuhn_calls = 0;

        auto off_ok_mid = [&](int off, int noff, bool has_S_zero) -> bool {
            if (has_S_zero && off == 0) return false;
            if (off >= sp1_lo) return false;
            if (sp2_lo <= sp2_hi) {
                if (off >= sp2_lo && off <= sp2_hi) return false;
            } else {
                if (off >= sp2_lo || off <= sp2_hi) return false;
            }
            for (int i = 0; i < noff; ++i) if (offs[i] == off) return false;
            if (gk_mid > 0 && sp2_lo <= sp2_hi && sp2_hi + gk_mid < sp1_lo - gk_mid) {
                if (off <= sp2_hi + gk_mid || off >= sp1_lo - gk_mid) return false;
            }
            return true;
        };

        int nf_order[MAX_ORPHANS + 1];
        int nnf = 0;
        auto push_nf = [&](int v) {
            if (v < 0 || v > H1) return;
            for (int i = 0; i < nnf; ++i) if (nf_order[i] == v) return;
            nf_order[nnf++] = v;
        };
        int center = std::min(H1, std::max(1, (H1 + 1) / 2));
        push_nf(H1);
        push_nf(center);
        push_nf(0);
        push_nf(H1 - 1);
        push_nf(1);
        for (int d = 1; d <= H1; ++d) { push_nf(center + d); push_nf(center - d); }

        const int per_nf_cap = (max_kuhn_calls > 0) ? 1 : 0;
        const int max_tree_nodes = (H1 <= 7) ? 0 : 2048;

        for (int nfi = 0; nfi < nnf; ++nfi) {
            if (max_kuhn_calls > 0 && kuhn_calls >= max_kuhn_calls) break;
            int nf_calls = 0, tree_nodes = 0;
            const int nf = nf_order[nfi];
            const int nb = H1 - nf;
            const bool has_S = (nf > 0);
            const int need_hdr_suf = (nf > 0) ? (nf - 1) : 0;

            auto build_bt = [&](auto &self_bt, int b_idx, int tail_pref, int noff) -> bool {
                if (max_tree_nodes > 0 && ++tree_nodes > max_tree_nodes) return false;
                if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
                if (b_idx == nb) {
                    if (nf > 0) {
                        int rem_idx = -1;
                        for (int i = 0; i < H1; ++i) if (!((used_mask >> i) & 1U)) { rem_idx = i; break; }
                        if (rem_idx < 0) return false;
                        fh[0] = ord_orph[rem_idx];
                    }
                    ++kuhn_calls;
                    ++nf_calls;
                    return attempt_reverse_kuhn(C, W, k_omit, ws, M, fh, nf, bt, nb, 0,
                        materialize_ord, out_ord, r_mid, w_mid);
                }
                for (int i = 0; i < H1; ++i) {
                    if ((used_mask >> i) & 1U) continue;
                    int val = ord_orph[i];
                    int npref = tail_pref + val;
                    if (npref >= p) npref -= p;
                    int off = sp2_lo + npref;
                    if (off >= p) off -= p;
                    if (!off_ok_mid(off, noff, has_S)) continue;
                    used_mask |= (1U << i);
                    bt[b_idx] = val;
                    offs[noff] = off;
                    if (self_bt(self_bt, b_idx + 1, npref, noff + 1)) return true;
                    used_mask &= ~(1U << i);
                    if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
                }
                return false;
            };

            auto build_hdr_suf = [&](auto &self_hdr, int placed_suf, int suff_sum, int noff) -> bool {
                if (max_tree_nodes > 0 && ++tree_nodes > max_tree_nodes) return false;
                if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
                if (placed_suf == need_hdr_suf) return build_bt(build_bt, 0, 0, noff);
                int target_pos = nf - 1 - placed_suf;
                for (int i = 0; i < H1; ++i) {
                    if ((used_mask >> i) & 1U) continue;
                    int val = ord_orph[i];
                    int nsuff = suff_sum + val;
                    if (nsuff >= p) nsuff -= p;
                    int off = (nsuff == 0) ? 0 : (p - nsuff);
                    if (!off_ok_mid(off, noff, true)) continue;
                    used_mask |= (1U << i);
                    fh[target_pos] = val;
                    offs[noff] = off;
                    if (self_hdr(self_hdr, placed_suf + 1, nsuff, noff + 1)) return true;
                    used_mask &= ~(1U << i);
                    if (max_kuhn_calls > 0 && (kuhn_calls >= max_kuhn_calls || nf_calls >= per_nf_cap)) return false;
                }
                return false;
            };

            used_mask = 0;
            if (build_hdr_suf(build_hdr_suf, 0, 0, 0)) return true;
        }
    }
    return false;
}

struct RationalStride {
    int d;
    int tier; // 1 = pair_collapse, 2 = parity_anchor, 3 = rational_coset_ext
};

static bool solve_general_k_tuple(
    const PrimeTables &C,
    const int *B,
    int k,
    bool materialize_ord,
    std::vector<int> &out_ord,
    int &tier_out
) {
    const int p = C.p;
    const int m = C.m;
    const int expected_t = p - 1 - k;
    tier_out = 0;
    if (expected_t < 0) return false;
    if (expected_t == 0) {
        if (materialize_ord) out_ord.clear();
        tier_out = 1;
        return true;
    }
    if (expected_t == 1) {
        for (int x = 1; x < p; ++x) {
            bool omit = false;
            for (int i = 0; i < k; ++i) if (B[i] == x) { omit = true; break; }
            if (!omit) {
                if (materialize_ord) out_ord = {x};
                tier_out = 1;
                return true;
            }
        }
        return false;
    }

    thread_local SolverScratch KW;
    KW.ensure(p);
    for (int i = 0; i < k; ++i) KW.forb_val[B[i]] = 1;
    auto clean_kw = [&]() {
        for (int i = 0; i < k; ++i) KW.forb_val[B[i]] = 0;
    };

    uint32_t sst = KW.next_stride_stamp();
    std::vector<RationalStride> strides;
    strides.reserve(k * k + 4 * k + 40);
    auto push_stride = [&](int d, int tier) {
        if (d <= 0 || d >= p) return;
        if (KW.stride_seen[d] == sst) return;
        KW.stride_seen[d] = sst;
        strides.push_back({d, tier});
    };

    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            push_stride(mod_norm(-int64_t(B[i] + B[j]) * C.inv2, p), 1);
        }
    }
    for (int i = 0; i < k; ++i) push_stride(p - B[i], 2);
    for (int i = 0; i < k; ++i) push_stride(int((int64_t(p - B[i]) * C.inv2) % p), 2);

    for (int i = 0; i < k; ++i) push_stride(int((int64_t(B[i]) * C.inv2) % p), 3);
    for (int i = 0; i < k; ++i) {
        for (int j = i + 1; j < k; ++j) {
            push_stride(mod_norm(int64_t(B[j] - B[i]) * C.inv2, p), 3);
            push_stride(mod_norm(-int64_t(B[i] + B[j]) * C.inv4, p), 3);
        }
    }
    const int k_asym = std::min(k, 6);
    for (int i = 0; i < k_asym; ++i) {
        for (int j = 0; j < k_asym; ++j) {
            if (i != j) push_stride(mod_norm(-int64_t(2 * B[i] + B[j]) * C.inv2, p), 3);
        }
    }
    const int k_trip = std::min(k, 7);
    for (int i = 0; i < k_trip; ++i) {
        for (int j = i + 1; j < k_trip; ++j) {
            for (int l = j + 1; l < k_trip; ++l) {
                push_stride(mod_norm(-int64_t(B[i] + B[j] + B[l]) * C.inv2, p), 3);
            }
        }
    }

    int sumB = 0;
    for (int i = 0; i < k; ++i) sumB = (sumB + B[i]) % p;
    const bool zero_sum_B = (sumB == 0);

    int guards[4] = {0, 0, 0, 0};
    int mid_guards[4] = {0, 0, 0, 0};
    int caps[4] = {0, 0, 0, 0};
    int n_passes = 1;
    if (p > 512) {
        guards[0] = m / 6;                mid_guards[0] = m / 10;                caps[0] = 3;
        guards[1] = std::max(16, m / 24); mid_guards[1] = std::max(12, m / 28);  caps[1] = 6;
        guards[2] = 16;                   mid_guards[2] = 12;                    caps[2] = 8;
        guards[3] = 0;                    mid_guards[3] = 0;                     caps[3] = 12;
        n_passes = 4;
    } else if (p > 180) {
        guards[0] = std::max(6, m / 6);   mid_guards[0] = std::max(4, m / 10);   caps[0] = 4;
        guards[1] = 0;                    mid_guards[1] = 0;                     caps[1] = 0;
        n_passes = 2;
    }

    int orphans[MAX_ORPHANS];
    std::vector<int> z1_buf(m + 2), z2_buf(m + 2);

    for (int pass = 0; pass < n_passes; ++pass) {
        int gk = guards[pass];
        int gk_mid = mid_guards[pass];
        for (size_t si = 0; si < strides.size(); ++si) {
            int d = strides[si].d;
            int tier = strides[si].tier;
            int ws = (2 * d) % p;
            int s_inv = C.inv[ws];
            uint32_t yst = KW.next_stamp();
            for (int i = 0; i < k; ++i) {
                KW.verE[int((int64_t(B[i]) * s_inv) % p)] = yst;
            }

            int H = 0, M = 0, M1 = 0, M2 = 0;
            if (KW.verE[m] != yst) orphans[H++] = m;
            for (int r = 1; r <= m - 1; ++r) {
                int u = C.elemL[2 * r - 1];
                int v = C.elemL[2 * r];
                bool fu = (KW.verE[u] == yst);
                bool fv = (KW.verE[v] == yst);
                if (!fu && !fv) {
                    KW.orig_u[M++] = u;
                    if (r <= C.a) z1_buf[M1++] = u;
                    else z2_buf[M2++] = u;
                } else if (!fu && fv) orphans[H++] = u;
                else if (fu && !fv) orphans[H++] = v;
            }
            if (KW.verE[2 * m] != yst) orphans[H++] = 2 * m;
            if (2 * M + H != expected_t || H > MAX_ORPHANS) continue;

            std::sort(orphans, orphans + H);
            int split_cap = caps[pass];
            if (split_cap == 0 && H > 6) split_cap = (H == 7) ? 128 : 48;
            int rot = (H > 0) ? int((si + size_t(pass * 3)) % size_t(H)) : 0;

            if (zero_sum_B && search_midsplice_splits(
                    C, KW, k, ws, z1_buf.data(), M1, z2_buf.data(), M2,
                    orphans, H, gk_mid, rot, split_cap, materialize_ord, out_ord)) {
                clean_kw();
                tier_out = tier;
                return true;
            }
            if (zero_sum_B) {
                for (int i = 0; i < M1; ++i) KW.orig_u[i] = z1_buf[i];
                for (int i = 0; i < M2; ++i) KW.orig_u[M1 + i] = z2_buf[i];
            }
            if (search_single_spine_splits(
                    C, KW, k, ws, M, orphans, H, gk, rot, split_cap, materialize_ord, out_ord)) {
                clean_kw();
                tier_out = tier;
                return true;
            }
            if (!zero_sum_B && pass >= 1 && search_midsplice_splits(
                    C, KW, k, ws, z1_buf.data(), M1, z2_buf.data(), M2,
                    orphans, H, gk_mid, rot, split_cap, materialize_ord, out_ord)) {
                clean_kw();
                tier_out = tier;
                return true;
            }
        }
    }
    clean_kw();
    return false;
}

// =============================================================================
// Burnside Canonical Orbit Enumeration & Exact __int128 Accounting
// =============================================================================

static inline int canonical_norm_mult(const int *B, int k, const PrimeTables &C) {
    const int p = C.p;
    int stab = 1;
    int tmp[MAX_K];
    for (int pi = 1; pi < k; ++pi) {
        int mul = C.inv[B[pi]];
        int m = 0;
        for (int j = 0; j < k; ++j) {
            if (j == pi) continue;
            tmp[m++] = int((int64_t(B[j]) * mul) % p);
        }
        sort_small(tmp, k - 1);
        for (int j = 0; j < k - 1; ++j) {
            if (tmp[j] < B[j + 1]) return 0;
            if (tmp[j] > B[j + 1]) break;
            if (j == k - 2) ++stab;
        }
    }
    return k / stab;
}

static unsigned __int128 binom_u128(int n, int r) {
    if (r < 0 || r > n) return 0;
    if (r > n - r) r = n - r;
    unsigned __int128 res = 1;
    for (int i = 1; i <= r; ++i) {
        res = (res * uint64_t(n - r + i)) / uint64_t(i);
    }
    return res;
}

static std::string u128_str(unsigned __int128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(char('0' + int(v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static bool sweep_prime_exhaustive_k(int p, int k, unsigned num_threads) {
    if (p - 1 < k) return true;
    auto t0 = std::chrono::steady_clock::now();
    PrimeTables C(p);

    if (p - 1 == k) {
        int B[MAX_K];
        for (int i = 0; i < k; ++i) B[i] = i + 1;
        std::vector<int> ord;
        int tier = 0;
        bool ok = solve_general_k_tuple(C, B, k, true, ord, tier) &&
                  independent_verify_ordering(p, B, k, ord);
        std::printf("[%s] p=%3d k=%2d (|A|=  0): orbits=         1 | subsets=1 (exp 1) | T1=1 T2=0 T3=0 | uncov=%d | 0.000s\n",
                    ok ? "VERIFIED" : "FAILED", p, k, ok ? 0 : 1);
        return ok;
    }
    if (p - 2 == k) {
        int B[MAX_K];
        for (int i = 0; i < k; ++i) B[i] = i + 1;
        std::vector<int> ord;
        int tier = 0;
        bool ok = solve_general_k_tuple(C, B, k, true, ord, tier) &&
                  independent_verify_ordering(p, B, k, ord);
        std::printf("[%s] p=%3d k=%2d (|A|=  1): orbits=         1 | subsets=%d (exp %d) | T1=%d T2=0 T3=0 | uncov=%d | 0.000s\n",
                    ok ? "VERIFIED" : "FAILED", p, k, p - 1, p - 1, p - 1, ok ? 0 : 1);
        return ok;
    }

    std::vector<std::pair<int, int>> work_uv;
    for (int u = 2; u <= p - (k - 1); ++u) {
        for (int v = u + 1; v <= p - (k - 2); ++v) {
            work_uv.push_back({u, v});
        }
    }

    std::atomic<size_t> next_w{0};
    std::atomic<uint64_t> tot_orbits{0}, tot_norm_tuples{0};
    std::atomic<uint64_t> tier1{0}, tier2{0}, tier3{0}, uncov{0}, ver_fails{0};
    std::mutex sum_mu;
    unsigned __int128 tot_subsets = 0;

    unsigned nt = std::max(1u, std::min<unsigned>(num_threads, unsigned(std::max<size_t>(1, work_uv.size()))));
    std::vector<std::thread> pool;

    for (unsigned ti = 0; ti < nt; ++ti) {
        pool.emplace_back([&]() {
            uint64_t l_orb = 0, l_tup = 0, l_t1 = 0, l_t2 = 0, l_t3 = 0, l_unc = 0, l_vfail = 0;
            unsigned __int128 l_sub = 0;
            int B[MAX_K];
            B[0] = 1;
            std::vector<int> ord;

            auto eval_b = [&]() {
                int nm = canonical_norm_mult(B, k, C);
                if (nm == 0) return;
                ++l_orb;
                l_tup += uint64_t(nm);
                unsigned __int128 orb_sub = (unsigned __int128)(uint64_t(p - 1)) * uint64_t(nm) / uint64_t(k);
                l_sub += orb_sub;

                const bool check_ext = (p <= 53) || ((l_orb & 31ULL) == 1ULL);
                int tier = 0;
                if (solve_general_k_tuple(C, B, k, check_ext, ord, tier)) {
                    if (tier == 1) l_t1 += uint64_t(nm);
                    else if (tier == 2) l_t2 += uint64_t(nm);
                    else l_t3 += uint64_t(nm);
                    if (check_ext && !independent_verify_ordering(p, B, k, ord)) {
                        ++l_vfail;
                    }
                } else {
                    ++l_unc;
                }
            };

            auto rec = [&](auto &self, int idx, int min_v) -> void {
                if (idx == k) { eval_b(); return; }
                int max_v = p - (k - idx);
                for (int x = min_v; x <= max_v; ++x) {
                    B[idx] = x;
                    self(self, idx + 1, x + 1);
                }
            };

            while (true) {
                size_t wi = next_w.fetch_add(1, std::memory_order_relaxed);
                if (wi >= work_uv.size()) break;
                B[1] = work_uv[wi].first;
                B[2] = work_uv[wi].second;
                rec(rec, 3, B[2] + 1);
            }

            tot_orbits += l_orb;
            tot_norm_tuples += l_tup;
            tier1 += l_t1;
            tier2 += l_t2;
            tier3 += l_t3;
            uncov += l_unc;
            ver_fails += l_vfail;
            std::lock_guard<std::mutex> lk(sum_mu);
            tot_subsets += l_sub;
        });
    }
    for (auto &th : pool) th.join();

    unsigned __int128 exp_tup = binom_u128(p - 2, k - 1);
    unsigned __int128 exp_sub = binom_u128(p - 1, k);
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

    bool ok = (uncov.load() == 0) &&
              (ver_fails.load() == 0) &&
              (unsigned __int128)(tot_norm_tuples.load()) == exp_tup &&
              (tot_subsets == exp_sub);

    std::printf(
        "[%s] p=%3d k=%2d (|A|=%3d): orbits=%10llu | subsets=%s (exp %s) | T1=%llu T2=%llu T3=%llu | uncov=%llu vfail=%llu | %.3fs\n",
        ok ? "VERIFIED" : "FAILED",
        p, k, p - 1 - k,
        (unsigned long long)tot_orbits.load(),
        u128_str(tot_subsets).c_str(),
        u128_str(exp_sub).c_str(),
        (unsigned long long)tier1.load(),
        (unsigned long long)tier2.load(),
        (unsigned long long)tier3.load(),
        (unsigned long long)uncov.load(),
        (unsigned long long)ver_fails.load(),
        secs
    );
    std::fflush(stdout);
    return ok;
}

static bool run_adversarial_battery(int p, int k, int samples) {
    if (!is_prime(p) || p <= k + 2) return false;
    auto t0 = std::chrono::steady_clock::now();
    PrimeTables C(p);
    std::mt19937_64 rng(20261226ULL + uint64_t(p) * 131ULL + uint64_t(k));

    std::vector<std::array<int, MAX_K>> tests;
    auto push_norm = [&](int *raw) {
        for (int i = 0; i < k; ++i) {
            if (raw[i] <= 0 || raw[i] >= p) return;
            for (int j = 0; j < i; ++j) if (raw[j] == raw[i]) return;
        }
        bool has1 = false;
        for (int i = 0; i < k; ++i) if (raw[i] == 1) has1 = true;
        if (!has1) {
            int inv0 = mod_pow(raw[0], p - 2, p);
            for (int i = 0; i < k; ++i) raw[i] = int((int64_t(raw[i]) * inv0) % p);
        }
        sort_small(raw, k);
        if (raw[0] != 1) return;
        std::array<int, MAX_K> arr{};
        for (int i = 0; i < k; ++i) arr[i] = raw[i];
        tests.push_back(arr);
    };

    int raw[MAX_K];
    // 1. Uniform random
    for (int s = 0; s < samples; ++s) {
        raw[0] = 1;
        for (int i = 1; i < k; ) {
            int x = int(rng() % uint64_t(p - 2)) + 2;
            bool dup = false;
            for (int j = 0; j < i; ++j) if (raw[j] == x) dup = true;
            if (!dup) raw[i++] = x;
        }
        push_norm(raw);
    }
    // 2. Zero-sum unpaired (sum(B) == 0 mod p, no opposite pairs)
    for (int s = 0, tries = 0; s < samples && tries < samples * 25; ++tries) {
        raw[0] = 1;
        int csum = 1;
        bool ok = true;
        for (int i = 1; i < k - 1; ++i) {
            int x = int(rng() % uint64_t(p - 2)) + 2;
            bool bad = (x == p - 1);
            for (int j = 0; j < i; ++j) if (raw[j] == x || raw[j] + x == p) bad = true;
            if (bad) { ok = false; break; }
            raw[i] = x;
            csum = (csum + x) % p;
        }
        if (!ok) continue;
        int last = (p - csum) % p;
        if (last <= 1) continue;
        for (int j = 0; j < k - 1; ++j) if (raw[j] == last || raw[j] + last == p) ok = false;
        if (!ok) continue;
        raw[k - 1] = last;
        size_t before = tests.size();
        push_norm(raw);
        if (tests.size() > before) ++s;
    }
    // 3. Mirror-symmetric B = -B (even k) or near-symmetric (odd k)
    int hp = k / 2;
    if (C.m >= hp + 1) {
        raw[0] = 1; raw[1] = p - 1;
        for (int r = 1; r < hp; ++r) { raw[2 * r] = r + 1; raw[2 * r + 1] = p - (r + 1); }
        if (k % 2 == 1) raw[k - 1] = C.m;
        push_norm(raw);
        for (int s = 0, tries = 0; s < samples / 2 && tries < samples * 15; ++tries) {
            raw[0] = 1; raw[1] = p - 1;
            bool ok = true;
            for (int r = 1; r < hp; ++r) {
                int a = int(rng() % uint64_t(C.m - 1)) + 2;
                for (int j = 0; j < 2 * r; ++j) if (raw[j] == a || raw[j] == p - a) ok = false;
                raw[2 * r] = a; raw[2 * r + 1] = p - a;
            }
            if (k % 2 == 1) {
                int c = int(rng() % uint64_t(p - 3)) + 2;
                for (int j = 0; j < k - 1; ++j) if (raw[j] == c) ok = false;
                raw[k - 1] = c;
            }
            if (ok) {
                size_t before = tests.size();
                push_norm(raw);
                if (tests.size() > before) ++s;
            }
        }
    }
    // 4. Short-arc & arithmetic progressions + 5. Multiplicative cosets/subgroups
    for (int d = 1; d <= std::min(p - 1, 48); ++d) {
        for (int i = 0; i < k; ++i) raw[i] = int((1 + int64_t(i) * d) % p);
        push_norm(raw);
    }
    int phi = p - 1;
    for (int d = 1; int64_t(d) * d <= phi; ++d) {
        if (phi % d != 0) continue;
        for (int st : {d, phi / d}) {
            int mult = mod_pow(C.g0, st, p), cur = 1;
            for (int i = 0; i < k; ++i) { raw[i] = cur; cur = int((int64_t(cur) * mult) % p); }
            push_norm(raw);
        }
    }

    int solved = 0;
    std::vector<int> ord;
    for (const auto &tt : tests) {
        int tier = 0;
        if (solve_general_k_tuple(C, tt.data(), k, true, ord, tier) &&
            independent_verify_ordering(p, tt.data(), k, ord)) {
            ++solved;
        }
    }
    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::printf("[ADVERSARIAL] p=%5d k=%2d (|A|=p-%2d): %d / %zu verified (%.6f%%) in %.3fs\n",
                p, k, k + 1, solved, tests.size(),
                tests.empty() ? 0.0 : (100.0 * double(solved) / double(tests.size())), secs);
    std::fflush(stdout);
    return solved == int(tests.size());
}

static bool run_self_test() {
    std::puts("=== [General-k Verifier] Running 5 Planted Negative Controls, 16-Bit B=-B Stress, & Small-Prime Sweeps ===");
    PrimeTables C13(13);
    int B13_sym[6] = {1, 2, 3, 10, 11, 12}; // Mirror-symmetric B = -B at k = 6, sum(B) = 0 mod 13
    std::vector<int> ord;
    int tier = 0;
    if (!solve_general_k_tuple(C13, B13_sym, 6, true, ord, tier) ||
        !independent_verify_ordering(13, B13_sym, 6, ord)) {
        std::puts("[FAIL] Valid p=13 k=6 symmetric B=-B tuple failed!");
        return false;
    }

    // Control 1: Wrong length
    auto bad_len = ord;
    bad_len.pop_back();
    if (independent_verify_ordering(13, B13_sym, 6, bad_len)) {
        std::puts("[FAIL] Negative control 1 (wrong length) was falsely accepted!");
        return false;
    }
    // Control 2: Contains 0
    auto bad_zero = ord;
    bad_zero[0] = 0;
    if (independent_verify_ordering(13, B13_sym, 6, bad_zero)) {
        std::puts("[FAIL] Negative control 2 (zero element) was falsely accepted!");
        return false;
    }
    // Control 3: Contains omitted element from B
    auto bad_omit = ord;
    bad_omit[0] = B13_sym[2];
    if (independent_verify_ordering(13, B13_sym, 6, bad_omit)) {
        std::puts("[FAIL] Negative control 3 (omitted element) was falsely accepted!");
        return false;
    }
    // Control 4: Contains duplicate element
    auto bad_dup_el = ord;
    bad_dup_el[1] = bad_dup_el[0];
    if (independent_verify_ordering(13, B13_sym, 6, bad_dup_el)) {
        std::puts("[FAIL] Negative control 4 (duplicate element) was falsely accepted!");
        return false;
    }
    // Control 5: Exact bijection of A = {4, 5, 6, 7, 8, 9} mod 13 with duplicate partial sum
    // [9, 5, 7, 6, 4, 8] has running sums [9, 1, 8, 1, 5, 0] mod 13 (s_2 == s_4 == 1 mod 13!)
    std::vector<int> bad_dup_sum = {9, 5, 7, 6, 4, 8};
    if (independent_verify_ordering(13, B13_sym, 6, bad_dup_sum)) {
        std::puts("[FAIL] Negative control 5 (duplicate partial sum s_2 == s_4 == 1 mod 13) was falsely accepted!");
        return false;
    }
    std::puts("[PASS] 5/5 planted negative controls properly rejected.");

    // 16-bit mirror-symmetric B = -B & zero-sum unpaired checks at p = 65,521 across k = 6, 8, 10, 12
    for (int k : {6, 8, 10, 12}) {
        if (!run_adversarial_battery(65521, k, 20)) return false;
    }

    // Exhaustive small-prime Burnside verification across k = 6 .. 12
    unsigned nth = std::max(1u, std::thread::hardware_concurrency());
    for (int p : {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}) {
        if (!sweep_prime_exhaustive_k(p, 6, nth)) return false;
    }
    for (int k = 7; k <= 12; ++k) {
        for (int p : {11, 13, 17, 19, 23}) {
            if (p - 1 >= k && !sweep_prime_exhaustive_k(p, k, nth)) return false;
        }
    }
    std::puts("=== ALL GENERAL-k SELF-TESTS, 16-BIT B=-B CHECKS, & EXHAUSTIVE SWEEPS PASSED ===");
    return true;
}

int main(int argc, char **argv) {
    unsigned nth = std::max(1u, std::thread::hardware_concurrency());
    int k_val = 6;
    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) {
            nth = unsigned(std::max(1, std::atoi(argv[++i])));
        } else if (arg == "--k" && i + 1 < argc) {
            k_val = std::atoi(argv[++i]);
            if (k_val < 3 || k_val > MAX_K) {
                std::fprintf(stderr, "Error: --k must be in [3, %d]\n", MAX_K);
                return 1;
            }
        } else if (arg == "--self-test") {
            return run_self_test() ? 0 : 1;
        } else if (arg == "--p" && i + 1 < argc) {
            int p = std::atoi(argv[++i]);
            if (!is_prime(p) || p - 1 < k_val) {
                std::fprintf(stderr, "Error: p=%d must be prime >= %d\n", p, k_val + 1);
                return 1;
            }
            return sweep_prime_exhaustive_k(p, k_val, nth) ? 0 : 1;
        } else if (arg == "--p-range" && i + 2 < argc) {
            int p_lo = std::atoi(argv[++i]);
            int p_hi = std::atoi(argv[++i]);
            for (int p = p_lo; p <= p_hi; ++p) {
                if (!is_prime(p) || p - 1 < k_val) continue;
                if (!sweep_prime_exhaustive_k(p, k_val, nth)) return 1;
            }
            return 0;
        } else if (arg == "--adversarial" && i + 3 < argc) {
            int p = std::atoi(argv[++i]);
            int k = std::atoi(argv[++i]);
            int samples = std::atoi(argv[++i]);
            return run_adversarial_battery(p, k, samples) ? 0 : 1;
        }
    }
    std::puts("Usage: reverse_kuhn_general_k_verifier [--self-test] [--k <5..20> --p <prime>] [--k <5..20> --p-range <lo> <hi>] [--adversarial <prime> <k> <samples>] [--threads <N>]");
    return 0;
}
