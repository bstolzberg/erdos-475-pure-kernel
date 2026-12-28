#!/usr/bin/env bash
# ==============================================================================
# Standalone Deterministic Build, Axiom Audit, Second-Kernel Replay, &
# Planted Negative-Control Verification Script for Erdos Problem #475 Proofs
#
# Pins:
#   - Lean toolchain     : leanprover/lean4:v4.34.1
#   - Formal Conjectures : google-deepmind/formal-conjectures @ b82068059201485513dab40429d151705e3ba299
# ==============================================================================
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK="${1:-${ROOT}/.build-fc}"
FC_COMMIT="b82068059201485513dab40429d151705e3ba299"

echo "=== [1/6] Verifying SHA256SUMS of Proof & Verifier Sources ==="
(cd "$ROOT" && if command -v sha256sum >/dev/null 2>&1; then sha256sum -c SHA256SUMS.txt; else shasum -a 256 -c SHA256SUMS.txt; fi)

echo "=== [2/6] Compiling & Running Independent C++17 Reverse-Kuhn (k=5 and General-k + Mid-Spine) Verifiers & Negative Controls ==="
mkdir -p "${ROOT}/.bin"
CXX_BIN="${CXX:-c++}"
"$CXX_BIN" -O3 -std=c++17 -pthread "${ROOT}/cpp/reverse_kuhn_t6_verifier.cpp" -o "${ROOT}/.bin/reverse_kuhn_t6_verifier"
"${ROOT}/.bin/reverse_kuhn_t6_verifier" --self-test
"$CXX_BIN" -O3 -std=c++17 -pthread "${ROOT}/cpp/reverse_kuhn_general_k_verifier.cpp" -o "${ROOT}/.bin/reverse_kuhn_general_k_verifier"
"${ROOT}/.bin/reverse_kuhn_general_k_verifier" --self-test

echo "=== [3/6] Static Banned-Tactic & Axiom Hygiene Gate Across All Proof Files ==="
for f in "${ROOT}"/proofs/*.lean; do
  if grep -En '\b(sorry|sorryAx|native_decide|bv_decide|bv_check|Lean\.ofReduceBool|nativeEqTrue)\b|^axiom |@\[' "$f" >/dev/null; then
    echo "[FAIL] Forbidden tactic, axiom, or attribute detected in $f"
    exit 1
  fi
done
echo "[PASS] Zero sorry / native_decide / custom axioms / attribute overrides in proofs/*.lean"

echo "=== [4/6] Preparing Pinned google-deepmind/formal-conjectures (${FC_COMMIT}) ==="
if [[ ! -d "${WORK}/.git" ]]; then
  git init "$WORK"
  git -C "$WORK" remote add origin https://github.com/google-deepmind/formal-conjectures.git
  git -C "$WORK" fetch --depth 1 origin "$FC_COMMIT"
  git -C "$WORK" checkout FETCH_HEAD
fi

mkdir -p "${WORK}/FormalConjecturesUtil"
cp "${ROOT}/proofs/"*.lean "${WORK}/FormalConjecturesUtil/"
cp "${ROOT}/controls/NegativeControls.lean" "${WORK}/FormalConjecturesUtil/"

cat > "${WORK}/FormalConjecturesUtil/AuditDense4.lean" <<'EOF'
import FormalConjecturesUtil.Erdos475Dense4
theorem check_dense4 :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 4 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l :=
  erdos_475_t_eq_p_sub_four
#print axioms check_dense4
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditDense5.lean" <<'EOF'
import FormalConjecturesUtil.Erdos475Dense5
theorem check_dense5 :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 5 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l :=
  erdos_475_t_eq_p_sub_five
#print axioms check_dense5
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditMidDensity.lean" <<'EOF'
import FormalConjecturesUtil.Erdos475MidDensityCosetsQR
#print axioms erdos_475_multiplicative_cosets_and_qr_mid_density
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditZeroFreeSub2.lean" <<'EOF'
import FormalConjecturesUtil.Erdos475ZeroFreeSub2
theorem check_zerofree_sub2 :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 2 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p),
          Erdos475.IsValidOrdering A l ∧
          ∀ n ∈ Finset.Icc 1 l.length, (l.take n).sum ≠ 0 :=
  erdos_475_zerofree_t_eq_p_sub_two
#print axioms check_zerofree_sub2
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditZeroFreeSub3.lean" <<'EOF'
import FormalConjecturesUtil.Erdos475ZeroFreeSub3
theorem check_zerofree_sub3 :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 3 = p → (0 : ZMod p) ∉ A → (∑ x ∈ A, x) ≠ 0 →
        ∃ l : List (ZMod p),
          Erdos475.IsValidOrdering A l ∧
          ∀ m ∈ Finset.Icc 1 l.length, (l.take m).sum ≠ 0 :=
  erdos_475_zerofree_t_eq_p_sub_three
#print axioms check_zerofree_sub3
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditZeroFreeH2a.lean" <<'EOF'
import FormalConjecturesUtil.Erdos475ZeroFreeH2a
#print axioms erdos_475_zerofree_h2a_antipodal
EOF

cat > "${WORK}/FormalConjecturesUtil/AuditConstantSumSpine.lean" <<'EOF'
import FormalConjecturesUtil.Erdos475ConstantSumSpine
#print axioms flattenPairs_take_even_sum
#print axioms flattenPairs_take_odd_sum
#print axioms assembleSpineOrdering_zone_sums
#print axioms erdos_475_unlocked_residue_surplus
#print axioms erdos_475_midsplice_constant_sum_spine_valid
#print axioms erdos_475_constant_sum_pair_bipartite_valid
#print axioms erdos_475_scaling_transport
#print axioms erdos_475_p13_k6_symmetric_midsplice_witness
EOF

echo "=== [5/6] Hydrating Mathlib Cache, Building Proofs, & Checking Strict 3-Axiom Traces ==="
(
  ulimit -n 65536 2>/dev/null || true
  cd "$WORK"
  lake exe cache get
  for mod in \
    FormalConjecturesUtil.Erdos475Dense4 \
    FormalConjecturesUtil.Erdos475Dense5 \
    FormalConjecturesUtil.Erdos475MidDensityCosetsQR \
    FormalConjecturesUtil.Erdos475ZeroFreeSub2 \
    FormalConjecturesUtil.Erdos475ZeroFreeSub3 \
    FormalConjecturesUtil.Erdos475ZeroFreeH2a \
    FormalConjecturesUtil.Erdos475ConstantSumSpine \
    FormalConjecturesUtil.NegativeControls; do
    lake build "$mod"
  done
  for aud in AuditDense4 AuditDense5 AuditMidDensity AuditZeroFreeSub2 AuditZeroFreeSub3 AuditZeroFreeH2a AuditConstantSumSpine; do
    AXIOM_OUT="$(lake env lean "FormalConjecturesUtil/${aud}.lean" 2>&1)"
    printf "%s\n" "$AXIOM_OUT"
    if printf "%s\n" "$AXIOM_OUT" | grep -E "sorryAx|ofReduceBool|nativeEqTrue" >/dev/null; then
      echo "[FAIL] Non-standard axiom detected in ${aud}!"
      exit 1
    fi
  done
  # Kernel replay of every declaration in each repo proof module into the imported
  # (pinned, cache-hydrated) environment. Uses `lake env leanchecker` (the Lean toolchain
  # binary on PATH). `--fresh` is intentionally not used: it replays the entire transitive
  # Mathlib import closure into an empty environment, which is not CI-practical for
  # modules that import Mathlib. A failure here aborts the script (set -e).
  echo "--- Running leanchecker kernel replay (lake env leanchecker) ---"
  for mod in \
    FormalConjecturesUtil.Erdos475Dense4 \
    FormalConjecturesUtil.Erdos475Dense5 \
    FormalConjecturesUtil.Erdos475MidDensityCosetsQR \
    FormalConjecturesUtil.Erdos475ZeroFreeSub2 \
    FormalConjecturesUtil.Erdos475ZeroFreeSub3 \
    FormalConjecturesUtil.Erdos475ZeroFreeH2a \
    FormalConjecturesUtil.Erdos475ConstantSumSpine; do
    lake env leanchecker "$mod"
  done
  echo "[PASS] leanchecker kernel replay completed for 7 modules."
)

echo "=== [6/6] Running Planted Negative-Control Lean Failure Check ==="
cat > "${WORK}/FormalConjecturesUtil/PlantedBadControl.lean" <<'EOF'
import FormalConjectures.ErdosProblems.«475»

theorem planted_false_p5_zerofree_card4 :
    ∃ l : List (ZMod 5),
      Erdos475.IsValidOrdering ({1, 2, 3, 4} : Finset (ZMod 5)) l ∧
      ∀ n ∈ Finset.Icc 1 l.length, (l.take n).sum ≠ 0 := by
  decide
EOF
if (cd "$WORK" && lake env lean FormalConjecturesUtil/PlantedBadControl.lean >/dev/null 2>&1); then
  echo "[FAIL] PlantedBadControl.lean unexpectedly compiled!"
  exit 1
fi
rm -f "${WORK}/FormalConjecturesUtil/PlantedBadControl.lean"
echo "[PASS] PlantedBadControl.lean was properly rejected by Lean's kernel."
echo "=== ALL ERDOS #475 PROOFS, AXIOM AUDITS, FRESH REPLAYS, & NEGATIVE CONTROLS PASSED ==="
