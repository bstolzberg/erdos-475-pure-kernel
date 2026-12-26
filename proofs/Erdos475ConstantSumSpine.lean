/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjectures.ErdosProblems.«475»

/-!
# General-`k` Constant-Sum (`-1`) Pair Spine & Mid-Spine Half-Period Splicing Reduction (`Erdos #475`)

Proves the all-`(p, k)` algebraic spine invariance, unlocked-residue surplus (`M + k + 1`),
Mid-Spine Half-Period Splicing reduction (resolving the `sum B = 0` / `B = -B` hyperplane),
multiplicative scaling transport, and a concrete kernel-checked symmetric `k = 6` (`|A| = p - 7`)
mirror-opposite witness at `p = 13` (`B = {1, 2, 3, 10, 11, 12}`).
-/

set_option maxHeartbeats 800000
set_option linter.style.namespace false

def flattenPairs {α : Type*} : List (α × α) → List α
  | [] => []
  | (u, v) :: ps => u :: v :: flattenPairs ps

lemma flattenPairs_length {α : Type*} :
    ∀ ps : List (α × α), (flattenPairs ps).length = 2 * ps.length
  | [] => rfl
  | (_, _) :: ps => by
    simp only [flattenPairs, List.length_cons, flattenPairs_length ps]
    omega

lemma mem_flattenPairs_iff {α : Type*} :
    ∀ (ps : List (α × α)) (x : α),
      x ∈ flattenPairs ps ↔ ∃ uv ∈ ps, x = uv.1 ∨ x = uv.2
  | [], _ => by simp [flattenPairs]
  | (u, v) :: ps, x => by
    simp only [flattenPairs, List.mem_cons, mem_flattenPairs_iff ps x]
    constructor
    · rintro (h1 | h2 | ⟨uv, huv, h⟩)
      · exact ⟨(u, v), Or.inl rfl, Or.inl h1⟩
      · exact ⟨(u, v), Or.inl rfl, Or.inr h2⟩
      · exact ⟨uv, Or.inr huv, h⟩
    · rintro ⟨uv, hhead | hmem, h⟩
      · rw [hhead] at h
        rcases h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨uv, hmem, h⟩)

/-- Invariant Even-Step Spine Law: for any list of `(-1)`-sum pairs in any commutative ring `R`,
the prefix sum after `2 * r` flattened elements equals `-(r : R)`, completely independent
of pair permutation and pair orientation flips. -/
theorem flattenPairs_take_even_sum {R : Type*} [CommRing R] :
    ∀ (ps : List (R × R)), (∀ uv ∈ ps, uv.1 + uv.2 = -1) →
      ∀ {r : ℕ}, r ≤ ps.length → ((flattenPairs ps).take (2 * r)).sum = -(r : R)
  | [], _, r, hr => by
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp [flattenPairs]
  | (_, _) :: _, _, 0, _ => by
    simp [flattenPairs]
  | (u, v) :: ps, hsum, r + 1, hr => by
    have huv : u + v = -1 := hsum (u, v) List.mem_cons_self
    have hrest : ∀ uv ∈ ps, uv.1 + uv.2 = -1 :=
      fun uv huv' => hsum uv (List.mem_cons_of_mem _ huv')
    have hr' : r ≤ ps.length := by
      simp only [List.length_cons] at hr
      omega
    have h2 : 2 * (r + 1) = 2 * r + 1 + 1 := by omega
    rw [h2]
    simp only [flattenPairs, List.take_succ_cons, List.sum_cons]
    rw [flattenPairs_take_even_sum ps hrest hr', ← add_assoc, huv]
    push_cast
    ring

/-- Odd-Step Prefix-Sum Law: after `2 * r + 1` flattened elements, the running sum is
`-(r : R) + (ps.get ⟨r, hr⟩).1`. -/
theorem flattenPairs_take_odd_sum {R : Type*} [CommRing R] :
    ∀ (ps : List (R × R)), (∀ uv ∈ ps, uv.1 + uv.2 = -1) →
      ∀ (r : ℕ) (hr : r < ps.length),
        ((flattenPairs ps).take (2 * r + 1)).sum = -(r : R) + (ps.get ⟨r, hr⟩).1
  | [], _, _, hr => by
    simp at hr
  | (u, v) :: _, _, 0, _ => by
    simp [flattenPairs]
  | (u, v) :: ps, hsum, r + 1, hr => by
    have huv : u + v = -1 := hsum (u, v) List.mem_cons_self
    have hrest : ∀ uv ∈ ps, uv.1 + uv.2 = -1 :=
      fun uv huv' => hsum uv (List.mem_cons_of_mem _ huv')
    have hr' : r < ps.length := by
      simp only [List.length_cons] at hr
      omega
    have h2 : 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 := by omega
    rw [h2]
    simp only [flattenPairs, List.take_succ_cons, List.sum_cons, List.get_eq_getElem,
      List.getElem_cons_succ]
    have ih := flattenPairs_take_odd_sum ps hrest r hr'
    simp only [List.get_eq_getElem] at ih
    rw [ih, ← add_assoc, huv]
    push_cast
    ring

lemma flattenPairs_sum {R : Type*} [CommRing R] (ps : List (R × R))
    (hsum : ∀ uv ∈ ps, uv.1 + uv.2 = -1) :
    (flattenPairs ps).sum = -(ps.length : R) := by
  have htake : (flattenPairs ps).take (2 * ps.length) = flattenPairs ps := by
    rw [← flattenPairs_length ps, List.take_length]
  rw [← htake]
  exact flattenPairs_take_even_sum ps hsum (le_refl _)

private lemma take_append_sum_of_le {R : Type*} [AddCommMonoid R] (a b : List R) {n : ℕ}
    (hn : n ≤ a.length) : ((a ++ b).take n).sum = (a.take n).sum := by
  rw [List.take_append_of_le_length hn]

private lemma take_append_sum_of_ge {R : Type*} [AddCommMonoid R] (a b : List R) {n : ℕ}
    (hn : a.length ≤ n) : ((a ++ b).take n).sum = a.sum + (b.take (n - a.length)).sum := by
  rw [List.take_append, List.take_of_length_le hn, List.sum_append]

/-- Assembled two-segment mid-spliced constant-sum pair sequence
`fh ++ flattenPairs pairs₁ ++ mid ++ flattenPairs pairs₂ ++ bt`.
Setting `mid = []` and `pairs₂ = []` recovers the single-spine decomposition;
setting `mid = [w_mid]` gives Mid-Spine Half-Period Splicing. -/
def assembleSpineOrdering {R : Type*}
    (fh : List R) (pairs₁ : List (R × R)) (mid : List R)
    (pairs₂ : List (R × R)) (bt : List R) : List R :=
  fh ++ flattenPairs pairs₁ ++ mid ++ flattenPairs pairs₂ ++ bt

lemma assembleSpineOrdering_length {R : Type*}
    (fh : List R) (pairs₁ : List (R × R)) (mid : List R)
    (pairs₂ : List (R × R)) (bt : List R) :
    (assembleSpineOrdering fh pairs₁ mid pairs₂ bt).length =
      fh.length + 2 * pairs₁.length + mid.length + 2 * pairs₂.length + bt.length := by
  simp only [assembleSpineOrdering, List.length_append, flattenPairs_length]

/-- Exact closed-form partial sums across all five zones of `assembleSpineOrdering`. -/
theorem assembleSpineOrdering_zone_sums {R : Type*} [CommRing R]
    (fh : List R) (pairs₁ : List (R × R)) (mid : List R)
    (pairs₂ : List (R × R)) (bt : List R)
    (hp₁ : ∀ uv ∈ pairs₁, uv.1 + uv.2 = -1)
    (hp₂ : ∀ uv ∈ pairs₂, uv.1 + uv.2 = -1) :
    let l := assembleSpineOrdering fh pairs₁ mid pairs₂ bt
    let S := fh.sum
    let S_mid := S - (pairs₁.length : R) + mid.sum
    let S_end := S_mid - (pairs₂.length : R)
    (∀ h ≤ fh.length, (l.take h).sum = (fh.take h).sum) ∧
    (∀ r ≤ pairs₁.length, (l.take (fh.length + 2 * r)).sum = S - (r : R)) ∧
    (∀ (r : ℕ) (hr : r < pairs₁.length),
      (l.take (fh.length + (2 * r + 1))).sum = S - (r : R) + (pairs₁.get ⟨r, hr⟩).1) ∧
    (∀ c ≤ mid.length,
      (l.take (fh.length + 2 * pairs₁.length + c)).sum = S - (pairs₁.length : R) + (mid.take c).sum) ∧
    (∀ j ≤ pairs₂.length,
      (l.take (fh.length + 2 * pairs₁.length + mid.length + 2 * j)).sum = S_mid - (j : R)) ∧
    (∀ (j : ℕ) (hj : j < pairs₂.length),
      (l.take (fh.length + 2 * pairs₁.length + mid.length + (2 * j + 1))).sum =
        S_mid - (j : R) + (pairs₂.get ⟨j, hj⟩).1) ∧
    (∀ b ≤ bt.length,
      (l.take (fh.length + 2 * pairs₁.length + mid.length + 2 * pairs₂.length + b)).sum =
        S_end + (bt.take b).sum) := by
  dsimp only
  set p1 := fh ++ flattenPairs pairs₁
  set p2 := p1 ++ mid
  set p3 := p2 ++ flattenPairs pairs₂
  have hp1_len : p1.length = fh.length + 2 * pairs₁.length := by
    simp [p1, flattenPairs_length]
  have hp2_len : p2.length = fh.length + 2 * pairs₁.length + mid.length := by
    simp [p2, hp1_len]
  have hp3_len : p3.length = fh.length + 2 * pairs₁.length + mid.length + 2 * pairs₂.length := by
    simp [p3, hp2_len, flattenPairs_length]
  have hp1_sum : p1.sum = fh.sum - (pairs₁.length : R) := by
    simp [p1, flattenPairs_sum pairs₁ hp₁, sub_eq_add_neg]
  have hp2_sum : p2.sum = fh.sum - (pairs₁.length : R) + mid.sum := by
    simp [p2, hp1_sum]
  have hp3_sum : p3.sum = fh.sum - (pairs₁.length : R) + mid.sum - (pairs₂.length : R) := by
    simp [p3, hp2_sum, flattenPairs_sum pairs₂ hp₂, sub_eq_add_neg]
  have hl_eq : assembleSpineOrdering fh pairs₁ mid pairs₂ bt = p3 ++ bt := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    rw [hl_eq, take_append_sum_of_le p3 bt (by omega),
      take_append_sum_of_le p2 (flattenPairs pairs₂) (by omega),
      take_append_sum_of_le p1 mid (by omega),
      take_append_sum_of_le fh (flattenPairs pairs₁) hh]
  · intro r hr
    rw [hl_eq, take_append_sum_of_le p3 bt (by omega),
      take_append_sum_of_le p2 (flattenPairs pairs₂) (by omega),
      take_append_sum_of_le p1 mid (by omega),
      take_append_sum_of_ge fh (flattenPairs pairs₁) (by omega),
      Nat.add_sub_cancel_left, flattenPairs_take_even_sum pairs₁ hp₁ hr, sub_eq_add_neg]
  · intro r hr
    rw [hl_eq, take_append_sum_of_le p3 bt (by omega),
      take_append_sum_of_le p2 (flattenPairs pairs₂) (by omega),
      take_append_sum_of_le p1 mid (by omega),
      take_append_sum_of_ge fh (flattenPairs pairs₁) (by omega),
      Nat.add_sub_cancel_left, flattenPairs_take_odd_sum pairs₁ hp₁ r hr]
    ring
  · intro c hc
    rw [hl_eq, take_append_sum_of_le p3 bt (by omega),
      take_append_sum_of_le p2 (flattenPairs pairs₂) (by omega),
      take_append_sum_of_ge p1 mid (by omega), hp1_sum, hp1_len, Nat.add_sub_cancel_left]
  · intro j hj
    rw [hl_eq, take_append_sum_of_le p3 bt (by omega),
      take_append_sum_of_ge p2 (flattenPairs pairs₂) (by omega),
      hp2_sum, hp2_len, Nat.add_sub_cancel_left,
      flattenPairs_take_even_sum pairs₂ hp₂ hj]
    ring
  · intro j hj
    rw [hl_eq, take_append_sum_of_le p3 bt (by omega),
      take_append_sum_of_ge p2 (flattenPairs pairs₂) (by omega),
      hp2_sum, hp2_len, Nat.add_sub_cancel_left,
      flattenPairs_take_odd_sum pairs₂ hp₂ j hj]
    ring
  · intro b hb
    rw [hl_eq, take_append_sum_of_ge p3 bt (by omega), hp3_sum, hp3_len, Nat.add_sub_cancel_left]

/-- Exact Locked-vs-Unlocked Residue Surplus Law for general `k` omissions (`|A| + k + 1 = p`):
whenever `L` locked spine/orphan partial sums are pairwise distinct in `ZMod p` (`L = H + M`)
and `|A| = 2 * M + H = p - 1 - k`, the complementary set `U` of unlocked residues available
for the `M` odd-step sums has exact cardinality `M + k + 1` (`k + 1` surplus holes). -/
theorem erdos_475_unlocked_residue_surplus
    (p k M H : ℕ) [NeZero p]
    (hcard_A : (2 * M + H) + k + 1 = p)
    (lockedSet : Finset (ZMod p))
    (hlocked_card : lockedSet.card = H + M) :
    (Finset.univ \ lockedSet).card = M + k + 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hlocked_card]
  omega

/-- Partitioning criterion reducing `Erdos475.IsValidOrdering` on any assembled spine/mid-spliced
constant-sum `(-1)`-pair sequence to disjointness between the locked spine/orphan partial sums
and injective odd-step sums. -/
theorem erdos_475_midsplice_constant_sum_spine_valid
    (p : ℕ) [NeZero p]
    (A : Finset (ZMod p))
    (fh : List (ZMod p))
    (pairs₁ : List (ZMod p × ZMod p))
    (mid : List (ZMod p))
    (pairs₂ : List (ZMod p × ZMod p))
    (bt : List (ZMod p))
    (hnodup : (assembleSpineOrdering fh pairs₁ mid pairs₂ bt).Nodup)
    (hset : (assembleSpineOrdering fh pairs₁ mid pairs₂ bt).toFinset = A)
    (lockedIdx oddIdx : Finset ℕ)
    (hcover : Finset.Icc 1 (assembleSpineOrdering fh pairs₁ mid pairs₂ bt).length =
      lockedIdx ∪ oddIdx)
    (hlocked_inj : ∀ i ∈ lockedIdx, ∀ j ∈ lockedIdx,
      ((assembleSpineOrdering fh pairs₁ mid pairs₂ bt).take i).sum =
        ((assembleSpineOrdering fh pairs₁ mid pairs₂ bt).take j).sum → i = j)
    (hodd_inj : ∀ i ∈ oddIdx, ∀ j ∈ oddIdx,
      ((assembleSpineOrdering fh pairs₁ mid pairs₂ bt).take i).sum =
        ((assembleSpineOrdering fh pairs₁ mid pairs₂ bt).take j).sum → i = j)
    (hdisj_sums : ∀ i ∈ lockedIdx, ∀ j ∈ oddIdx,
      ((assembleSpineOrdering fh pairs₁ mid pairs₂ bt).take i).sum ≠
        ((assembleSpineOrdering fh pairs₁ mid pairs₂ bt).take j).sum) :
    Erdos475.IsValidOrdering A (assembleSpineOrdering fh pairs₁ mid pairs₂ bt) := by
  refine ⟨hnodup, hset, ?_⟩
  intro m hm n hn hsum
  rw [hcover, Finset.mem_union] at hm hn
  rcases hm with hml | hmo
  · rcases hn with hnl | hno
    · exact hlocked_inj m hml n hnl hsum
    · exact False.elim (hdisj_sums m hml n hno hsum)
  · rcases hn with hnl | hno
    · exact False.elim (hdisj_sums n hnl m hmo hsum.symm)
    · exact hodd_inj m hmo n hno hsum

/-- Explicit Decoupled Bipartite Matching Theorem for Single-Spine Constant-Sum (`-1`) Pairs
(`l = fh ++ flattenPairs pairs ++ bt`, valid for all primes `p` and arbitrary `k` omissions):
if the `H` orphan sums (`fh`, `bt`) and `M` invariant even-step spine sums `fh.sum - (r + 1)`
are pairwise distinct and the `M` odd-step sums `fh.sum - r + (pairs[r]).1` match injectively
into the `p - (H + M) = M + k + 1` unlocked residues, then `Erdos475.IsValidOrdering A l` holds. -/
theorem erdos_475_constant_sum_pair_bipartite_valid
    (p : ℕ) [NeZero p]
    (A : Finset (ZMod p))
    (fh : List (ZMod p))
    (pairs : List (ZMod p × ZMod p))
    (bt : List (ZMod p))
    (hpairs : ∀ uv ∈ pairs, uv.1 + uv.2 = -1)
    (hnodup : (fh ++ flattenPairs pairs ++ bt).Nodup)
    (hset : (fh ++ flattenPairs pairs ++ bt).toFinset = A)
    (lockedSums : Finset (ZMod p))
    (hfh_mem : ∀ h ∈ Finset.Icc 1 fh.length, (fh.take h).sum ∈ lockedSums)
    (heven_mem : ∀ r < pairs.length, fh.sum - ((r + 1 : ℕ) : ZMod p) ∈ lockedSums)
    (hbt_mem : ∀ b ∈ Finset.Icc 1 bt.length,
      fh.sum - (pairs.length : ZMod p) + (bt.take b).sum ∈ lockedSums)
    (hfh_inj : ∀ h₁ ∈ Finset.Icc 1 fh.length, ∀ h₂ ∈ Finset.Icc 1 fh.length,
      (fh.take h₁).sum = (fh.take h₂).sum → h₁ = h₂)
    (heven_inj : ∀ r₁ < pairs.length, ∀ r₂ < pairs.length,
      fh.sum - ((r₁ + 1 : ℕ) : ZMod p) = fh.sum - ((r₂ + 1 : ℕ) : ZMod p) → r₁ = r₂)
    (hbt_inj : ∀ b₁ ∈ Finset.Icc 1 bt.length, ∀ b₂ ∈ Finset.Icc 1 bt.length,
      (bt.take b₁).sum = (bt.take b₂).sum → b₁ = b₂)
    (hfh_even_disj : ∀ h ∈ Finset.Icc 1 fh.length, ∀ r < pairs.length,
      (fh.take h).sum ≠ fh.sum - ((r + 1 : ℕ) : ZMod p))
    (hfh_bt_disj : ∀ h ∈ Finset.Icc 1 fh.length, ∀ b ∈ Finset.Icc 1 bt.length,
      (fh.take h).sum ≠ fh.sum - (pairs.length : ZMod p) + (bt.take b).sum)
    (heven_bt_disj : ∀ r < pairs.length, ∀ b ∈ Finset.Icc 1 bt.length,
      fh.sum - ((r + 1 : ℕ) : ZMod p) ≠ fh.sum - (pairs.length : ZMod p) + (bt.take b).sum)
    (hodd_unlocked : ∀ (r : ℕ) (hr : r < pairs.length),
      fh.sum - (r : ZMod p) + (pairs.get ⟨r, hr⟩).1 ∉ lockedSums)
    (hodd_inj : ∀ (r₁ : ℕ) (hr₁ : r₁ < pairs.length) (r₂ : ℕ) (hr₂ : r₂ < pairs.length),
      fh.sum - (r₁ : ZMod p) + (pairs.get ⟨r₁, hr₁⟩).1 =
        fh.sum - (r₂ : ZMod p) + (pairs.get ⟨r₂, hr₂⟩).1 → r₁ = r₂) :
    Erdos475.IsValidOrdering A (fh ++ flattenPairs pairs ++ bt) := by
  have hasm : assembleSpineOrdering fh pairs [] [] bt = fh ++ flattenPairs pairs ++ bt := by
    simp [assembleSpineOrdering, flattenPairs]
  have hz := assembleSpineOrdering_zone_sums fh pairs [] [] bt hpairs (by simp)
  rcases hz with ⟨hz_fh, hz_ev, hz_od, _, _, _, hz_bt⟩
  simp only [hasm, List.length_nil, List.sum_nil, mul_zero, add_zero, Nat.cast_zero, sub_zero] at hz_fh hz_ev hz_od hz_bt
  let L := (fh ++ flattenPairs pairs ++ bt).length
  have hL : L = fh.length + 2 * pairs.length + bt.length := by
    simp [L, flattenPairs_length]
  classical
  let oddIdx : Finset ℕ := (Finset.range pairs.length).image (fun r => fh.length + (2 * r + 1))
  let lockedIdx : Finset ℕ := Finset.Icc 1 L \ oddIdx
  have hcover : Finset.Icc 1 L = lockedIdx ∪ oddIdx := by
    ext n
    simp only [lockedIdx, oddIdx, Finset.mem_union, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      by_cases ho : ∃ a < pairs.length, fh.length + (2 * a + 1) = n
      · exact Or.inr ho
      · exact Or.inl ⟨hn, ho⟩
    · rintro (⟨hn, _⟩ | ⟨a, ha, rfl⟩)
      · exact hn
      · omega
  have hlocked_class : ∀ i ∈ lockedIdx,
      (1 ≤ i ∧ i ≤ fh.length) ∨
      (∃ r < pairs.length, i = fh.length + 2 * (r + 1)) ∨
      (∃ b ∈ Finset.Icc 1 bt.length, i = fh.length + 2 * pairs.length + b) := by
    intro i hi
    simp only [lockedIdx, oddIdx, Finset.mem_sdiff, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_range] at hi
    rcases hi with ⟨⟨hi1, hi2⟩, hnot_odd⟩
    by_cases h1 : i ≤ fh.length
    · exact Or.inl ⟨hi1, h1⟩
    · by_cases h2 : i ≤ fh.length + 2 * pairs.length
      · right; left
        let d := i - fh.length
        have hd_pos : 1 ≤ d := by omega
        have hd_le : d ≤ 2 * pairs.length := by omega
        have hd_even : d % 2 = 0 := by
          by_contra hodd
          have hr_lt : d / 2 < pairs.length := by omega
          apply hnot_odd
          refine ⟨d / 2, hr_lt, ?_⟩
          omega
        refine ⟨d / 2 - 1, by omega, ?_⟩
        omega
      · right; right
        refine ⟨i - (fh.length + 2 * pairs.length), ?_, by omega⟩
        rw [Finset.mem_Icc]
        omega
  have hlocked_in_set : ∀ i ∈ lockedIdx,
      ((fh ++ flattenPairs pairs ++ bt).take i).sum ∈ lockedSums := by
    intro i hi
    rcases hlocked_class i hi with ⟨h1, h2⟩ | ⟨r, hr, rfl⟩ | ⟨b, hb, rfl⟩
    · rw [hz_fh i h2]
      exact hfh_mem i (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    · rw [hz_ev (r + 1) (by omega)]
      exact heven_mem r hr
    · obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hb
      rw [hz_bt b hb2]
      exact hbt_mem b hb
  rw [← hasm]
  refine erdos_475_midsplice_constant_sum_spine_valid p A fh pairs [] [] bt
    (by rw [hasm]; exact hnodup) (by rw [hasm]; exact hset)
    lockedIdx oddIdx (by rw [hasm]; exact hcover) ?_ ?_ ?_
  · intro i hi j hj hsum
    simp only [hasm] at hsum
    rcases hlocked_class i hi with ⟨hi1, hi2⟩ | ⟨ri, hri, rfl⟩ | ⟨bi, hbi, rfl⟩
    · rw [hz_fh i hi2] at hsum
      have hi_mem : i ∈ Finset.Icc 1 fh.length := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
      rcases hlocked_class j hj with ⟨hj1, hj2⟩ | ⟨rj, hrj, rfl⟩ | ⟨bj, hbj, rfl⟩
      · rw [hz_fh j hj2] at hsum
        exact hfh_inj i hi_mem j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) hsum
      · rw [hz_ev (rj + 1) (by omega)] at hsum
        exact False.elim (hfh_even_disj i hi_mem rj hrj hsum)
      · rw [hz_bt bj (Finset.mem_Icc.mp hbj).2] at hsum
        exact False.elim (hfh_bt_disj i hi_mem bj hbj hsum)
    · rw [hz_ev (ri + 1) (by omega)] at hsum
      rcases hlocked_class j hj with ⟨hj1, hj2⟩ | ⟨rj, hrj, rfl⟩ | ⟨bj, hbj, rfl⟩
      · rw [hz_fh j hj2] at hsum
        exact False.elim (hfh_even_disj j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) ri hri hsum.symm)
      · rw [hz_ev (rj + 1) (by omega)] at hsum
        have hrr := heven_inj ri hri rj hrj hsum
        omega
      · rw [hz_bt bj (Finset.mem_Icc.mp hbj).2] at hsum
        exact False.elim (heven_bt_disj ri hri bj hbj hsum)
    · rw [hz_bt bi (Finset.mem_Icc.mp hbi).2] at hsum
      rcases hlocked_class j hj with ⟨hj1, hj2⟩ | ⟨rj, hrj, rfl⟩ | ⟨bj, hbj, rfl⟩
      · rw [hz_fh j hj2] at hsum
        exact False.elim (hfh_bt_disj j (Finset.mem_Icc.mpr ⟨hj1, hj2⟩) bi hbi hsum.symm)
      · rw [hz_ev (rj + 1) (by omega)] at hsum
        exact False.elim (heven_bt_disj rj hrj bi hbi hsum.symm)
      · rw [hz_bt bj (Finset.mem_Icc.mp hbj).2] at hsum
        have hbb := hbt_inj bi hbi bj hbj (add_left_cancel hsum)
        omega
  · intro i hi j hj hsum
    simp only [hasm] at hsum
    simp only [oddIdx, Finset.mem_image, Finset.mem_range] at hi hj
    rcases hi with ⟨ri, hri, rfl⟩
    rcases hj with ⟨rj, hrj, rfl⟩
    rw [hz_od ri hri, hz_od rj hrj] at hsum
    have hrr := hodd_inj ri hri rj hrj hsum
    omega
  · intro i hi j hj hsum
    simp only [hasm] at hsum
    simp only [oddIdx, Finset.mem_image, Finset.mem_range] at hj
    rcases hj with ⟨rj, hrj, rfl⟩
    rw [hz_od rj hrj] at hsum
    have hin : ((fh ++ flattenPairs pairs ++ bt).take i).sum ∈ lockedSums :=
      hlocked_in_set i hi
    rw [hsum] at hin
    exact hodd_unlocked rj hrj hin

/-- Multiplicative Scaling Transport for General `k` Omissions (`Erdos #475`):
for any prime `p` and nonzero multiplier `ws : ZMod p`, a valid spine/mid-spliced ordering `l`
for the preimage `Y_comp = {y | ws * y ∈ A}` maps via `List.map (ws * ·)` to a valid
`Erdos475.IsValidOrdering` for `A`. -/
theorem erdos_475_scaling_transport
    (p : ℕ) [Fact p.Prime]
    (A : Finset (ZMod p))
    (ws : ZMod p) (hws : ws ≠ 0)
    (l : List (ZMod p))
    (hvalid : Erdos475.IsValidOrdering (Finset.univ.filter (fun y => ws * y ∈ A)) l) :
    Erdos475.IsValidOrdering A (l.map (fun y => ws * y)) := by
  rcases hvalid with ⟨hnodup, hset, hpref⟩
  have hinj : Function.Injective (fun y : ZMod p => ws * y) :=
    fun _ _ h => mul_left_cancel₀ hws h
  have hmap_sum : ∀ w : List (ZMod p), (w.map (fun y => ws * y)).sum = ws * w.sum := by
    intro w
    induction w with
    | nil => simp
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨hnodup.map hinj, ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y ∈ Finset.univ.filter (fun z => ws * z ∈ A) := by
        rw [← hset, List.mem_toFinset]
        exact hy
      simpa using hy'
    · intro hx
      refine ⟨ws⁻¹ * x, ?_, mul_inv_cancel_left₀ hws x⟩
      rw [← List.mem_toFinset, hset]
      simp [mul_inv_cancel_left₀ hws x, hx]
  · intro m hm n hn hsum
    rw [List.length_map] at hm hn
    rw [← List.map_take, ← List.map_take, hmap_sum, hmap_sum] at hsum
    exact hpref m hm n hn (mul_left_cancel₀ hws hsum)

/-- Concrete Kernel-Checked Non-Vacuity Witness at `k = 6` (`|A| = p - 7`) on a Mirror-Symmetric
Zero-Sum Omitted Set `B = -B = {1, 2, 3, 10, 11, 12} ⊂ (ZMod 13)^×` (`sum B = 0 mod 13`):
Mid-Spine Half-Period Splicing places Zone-2 even `(-1)`-pair `(8, 4)` (`8 + 4 = 12 = -1 mod 13`),
mid-spine singleton `6` (`m = (13 - 1)/2 = 6`), and Zone-1 odd `(-1)`-pair `(5, 7)` (`5 + 7 = 12 = -1 mod 13`)
after header `[9]` (`nb = 0`), yielding `[9, 8, 4, 6, 5, 7]` with pairwise-distinct partial sums
`[9, 4, 8, 1, 6, 0]` modulo `13`. -/
theorem erdos_475_p13_k6_symmetric_midsplice_witness :
    let A : Finset (ZMod 13) := {4, 5, 6, 7, 8, 9}
    let l : List (ZMod 13) := assembleSpineOrdering [9] [(8, 4)] [6] [(5, 7)] []
    A.card + 7 = 13 ∧
    (0 : ZMod 13) ∉ A ∧
    Erdos475.IsValidOrdering A l := by
  decide
