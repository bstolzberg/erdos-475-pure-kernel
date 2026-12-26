# Pure-Kernel Lean 4 Proofs and Reverse-Kuhn Constant-Sum Matching for Erdos Problem #475

**Author:** Bob Stolzberg  
**License:** Apache-2.0 (matching `google-deepmind/formal-conjectures`)  
**Pinned Upstream:** `google-deepmind/formal-conjectures` @ `b82068059201485513dab40429d151705e3ba299` (`leanprover/lean4:v4.34.1`)

**Erdos Problem #475 (Graham, 1971) remains open in general.** This repository provides **six pure-kernel Lean 4 (`v4.34.1`) partial-result theorems** (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only, independently cross-checked in a second kernel via `Nanoda 0.4.33` and `leanchecker --fresh`) together with a standalone C++17 **Reverse-Kuhn Constant-Sum (`-1`) Pair-Matching** generator and independent verifier for `|A| = p - 6` across all primes `7 <= p <= 251` (`61.30 billion` subsets) and `p = 65,521` wind-tunnel samples.

---

## 1. Summary of Verified Partial Results

Every Lean file imports unmodified `FormalConjectures.ErdosProblems.«475»` and proves theorems directly over `Erdos475.IsValidOrdering`:

| File | Main Theorem | Regime Proved (All Primes `p`) | Axioms (`0` `native_decide`) | `source_sha256` & Second-Kernel Count |
|---|---|---|---|---|
| `proofs/Erdos475Dense5.lean` | `erdos_475_t_eq_p_sub_five` | **All primes `p`, all `A subset F_p \ {0}` with `|A| = p - 5`** (`A.card + 5 = p`, zero-sum and non-zero-sum) | `[propext, Classical.choice, Quot.sound]` | `94cb55ac...` (`8,840` Nanoda decls; DigiCert RFC-3161 sealed `2026-12-21T18:20:46Z`) |
| `proofs/Erdos475Dense4.lean` | `erdos_475_t_eq_p_sub_four` | **All primes `p`, all `A subset F_p \ {0}` with `|A| = p - 4`** (`A.card + 4 = p`, zero-sum and non-zero-sum) | `[propext, Classical.choice, Quot.sound]` | `9b198845...` (`7,955` Nanoda decls; DigiCert RFC-3161 sealed `2026-12-21T06:56:44Z`) |
| `proofs/Erdos475MidDensityCosetsQR.lean` | `erdos_475_multiplicative_cosets_and_qr_mid_density` | **All primes `p`, every nontrivial multiplicative subgroup coset `c * <h>` (`orderOf h >= 2`), plus mid-density `|A| = (p - 1)/2` quadratic residues `QR_p` and non-residues `QNR_p` (`p >= 5`)**, with strict interior zero-free partial sums | `[propext, Classical.choice, Quot.sound]` | `a88c1c0f...` (`13,635` Nanoda decls; DigiCert RFC-3161 sealed `2026-12-22T10:10:19Z`) |
| `proofs/Erdos475ZeroFreeSub2.lean` | `erdos_475_zerofree_t_eq_p_sub_two` | **Alspach Strong / Zero-Free (`(l.take n).sum != 0` for all `1 <= n <= |A|`)** for **all primes `p` and all `|A| = p - 2`** (sharp global ceiling: `|A| = p - 1` always has total sum `0` for odd `p >= 3`, proved in `controls/NegativeControls.lean`) | `[propext, Classical.choice, Quot.sound]` | `309f6d26...` (`7,062` Nanoda decls; DigiCert RFC-3161 sealed `2026-12-21T19:46:08Z`) |
| `proofs/Erdos475ZeroFreeSub3.lean` | `erdos_475_zerofree_t_eq_p_sub_three` | **Alspach Strong / Zero-Free** for **all primes `p` and all non-zero-sum `|A| = p - 3`** (`sum A != 0`), yielding directed Hamiltonian paths in `Cay(Z_p, A)` | `[propext, Classical.choice, Quot.sound]` | `5248869a...` (`6,896` Nanoda decls; DigiCert RFC-3161 sealed `2026-12-21T10:07:57Z`) |
| `proofs/Erdos475ZeroFreeH2a.lean` | `erdos_475_zerofree_h2a_antipodal` | **Alspach Strong / Zero-Free** for **all primes `p` and all antipodal-complement `|A| = p - 4`** (`B = {1, u, v}` with an opposite pair) | `[propext, Classical.choice, Quot.sound]` | `d26d7867...` (`6,458` Nanoda decls; DigiCert RFC-3161 sealed `2026-12-21T10:18:17Z`) |
| `cpp/reverse_kuhn_t6_verifier.cpp` | Computational (`|A| = p - 6`) | **Exhaustive `|A| = p - 6` (`5` omitted residues) verification across all primes `7 <= p <= 251` (`61,303,549,218` subsets / `292,109,983` Burnside orbits, `0` misses, `0` DFS)** + `p = 65,521` wind tunnel via `20` closed-form strides & Reverse-Kuhn `(-1)`-pair matching | Standalone C++17 + separate `independent_verify_ordering` + 4 negative controls | Verified on Apple M5 Pro (`p = 101..251` in `46.7 min`; `p = 101` in `4.08s`; `p = 53` in `0.14s`) |

---

## 2. Prior Work & Honest Attribution

- **Published Literature:** Graham (1971) proved `|A| = p - 1`. Hicks, Ollis & Schmitt (2019, `arXiv:1809.02684`) proved `|A| >= p - 3` (and Alspach zero-free `p - 3` for non-zero-sum sets). Costa & Pellegrini (2020) proved `|A| <= 12`; Kravitz (`arXiv:2407.01835`) and Bedert & Kravitz (`arXiv:2409.07403`) proved sub-logarithmic/rectification bounds; Costa, Della Fiore, Fontana & Vena (`arXiv:2603.20961`) proved `|A| <= 20`. Pham & Sauermann (`arXiv:2602.15797`), Kuang & Wang (`arXiv:2610.34424`), and Nguyen, Tran & Vu (`arXiv:2610.40712`) established the conjecture for all sufficiently large primes `p >= p_0` with non-effective constants.
- **Recent December 2026 Public Tracker Context (`erdosproblemaday.com`):**
  - Josep Tormo Costa (`hx29xm`, Dec 21-22) posted an elementary prose proof for `|A| = p - 4` and `p - 5` (no Lean formalization) and finite C++ sweeps at `p = 47` (`z66cvq`) and `p = 53` (`s5rq2u`).
  - Jose Antonio Ponce Ceron (`j4u5dp`, Dec 22) posted a Lean 4.36.0 proof for `|A| >= p - 4` (does not formalize `|A| = p - 5`, mid-density `QR_p`, or Alspach zero-free orderings).
  - Adrian Gonzalez Mesa (`bw8ege`, Dec 23-24) posted a computer-assisted Lean 4.37.1 proof for `|A| = p - 6` that relies on a `native_decide` compiled evaluation across `2,418` intermediate primes.
- **What This Repository Contributes:**
  1. **First pure-kernel (`0` `native_decide`) Lean 4 + second-kernel (`Nanoda` / `leanchecker`) proof of `|A| = p - 5` for all primes `p`** (`Erdos475Dense5.lean`, sealed `2026-12-21T18:20:46Z`), alongside our `2026-12-21T06:56:44Z` pure-kernel `|A| = p - 4` proof (`Erdos475Dense4.lean`).
  2. **First all-primes mid-density `|A| = (p - 1)/2` (`QR_p` and `QNR_p`) and general multiplicative-coset `c * <h>` Lean 4 proof** (`Erdos475MidDensityCosetsQR.lean`), including strict interior zero-freeness.
  3. **First all-primes Alspach strong / zero-free Lean 4 proof suite** (`|A| = p - 2`, non-zero-sum `|A| = p - 3`, and antipodal `|A| = p - 4`, plus sharp `|A| = p - 1` impossibility control).
  4. **Reverse-Kuhn Constant-Sum (`-1`) Pair-Matching C++17 solver and independent verifier** extending exhaustive finite `|A| = p - 6` verification from `p <= 53` through **all 8-bit primes `p <= 251` (`61.30B` subsets, `0` backtracking DFS)**.

---

## 3. One-Command Local Reproduction

Requires `elan` (`leanprover/lean4:v4.34.1`), `git`, and a C++17 compiler (`clang++` or `g++`):

```bash
chmod +x scripts/setup_and_verify.sh
./scripts/setup_and_verify.sh
```

To run the standalone C++17 Reverse-Kuhn `|A| = p - 6` verifier directly:

```bash
c++ -O3 -std=c++17 -pthread cpp/reverse_kuhn_t6_verifier.cpp -o reverse_kuhn_t6_verifier
./reverse_kuhn_t6_verifier --self-test            # runs 4 negative controls + exhaustive p = 7 .. 53
./reverse_kuhn_t6_verifier --p 101                # verifies all 75,287,520 subsets (752,876 orbits) at p = 101 in ~4s
./reverse_kuhn_t6_verifier --p-range 101 251      # verifies all 29 primes p = 101 .. 251 (61.10B subsets)
./reverse_kuhn_t6_verifier --wind-tunnel 65521 5000
```
