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
# All-Primes Alspach Strong / Zero-Free Sequenceability at `t = p - 3`
-/

set_option maxHeartbeats 800000
set_option linter.style.namespace false

def elemNat (m i : ℕ) : ℕ :=
  let a := m / 2
  let b := m - 1 - a
  if i = 0 then m
  else if i ≤ 2 * a then
    let d := i - 1
    let j := d / 2
    if d % 2 = 0 then 2 * j + 1 else 2 * m - (2 * j + 1)
  else if i ≤ 2 * m - 2 then
    let e := i - (2 * a + 1)
    let t := e / 2
    if e % 2 = 0 then 2 * m - 2 * (b - t) else 2 * (b - t)
  else 2 * m

def prefNat (m n : ℕ) : ℕ :=
  let a := m / 2
  let b := m - 1 - a
  if n = 0 then 0
  else if n = 1 then m
  else if n ≤ 2 * a + 1 then
    let d := n - 2
    let j := d / 2
    if d % 2 = 0 then m + 1 + j else m - 1 - j
  else if n ≤ 2 * m - 1 then
    let e := n - (2 * a + 2)
    let t := e / 2
    if e % 2 = 0 then 2 * m + 1 - b + t else m - 1 - a - t
  else 0

lemma elemNat_bounds {m i : ℕ} (hm : 1 ≤ m) (hi : i < 2 * m) :
    1 ≤ elemNat m i ∧ elemNat m i < 2 * m + 1 := by
  unfold elemNat
  dsimp only []
  split_ifs <;> omega

lemma elemNat_inj {m i₁ i₂ : ℕ} (hm : 1 ≤ m) (h₁ : i₁ < 2 * m) (h₂ : i₂ < 2 * m)
    (heq : elemNat m i₁ = elemNat m i₂) : i₁ = i₂ := by
  unfold elemNat at heq
  dsimp only [] at heq
  split_ifs at heq <;> omega

lemma elemNat_adj_of_sum_two_mul_any {m ip iq : ℕ} (hm : 3 ≤ m)
    (hlt : ip < iq) (hq : iq < 2 * m)
    (hsum : elemNat m ip + elemNat m iq = 2 * m) :
    1 ≤ ip ∧ ip ≤ 2 * m - 3 ∧ iq = ip + 1 := by
  unfold elemNat at hsum
  dsimp only [] at hsum
  split_ifs at hsum <;> omega

lemma prefNat_lt {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m) :
    prefNat m n < 2 * m + 1 := by
  unfold prefNat
  dsimp only []
  split_ifs <;> omega

lemma prefNat_two_mul {m : ℕ} (hm : 1 ≤ m) : prefNat m (2 * m) = 0 := by
  unfold prefNat
  dsimp only []
  split_ifs <;> omega

lemma prefNat_inj {m n₁ n₂ : ℕ} (hm : 1 ≤ m)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m)
    (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m)
    (heq : prefNat m n₁ = prefNat m n₂) : n₁ = n₂ := by
  unfold prefNat at heq
  dsimp only [] at heq
  split_ifs at heq <;> omega

lemma prefNat_step_nat {m i : ℕ} (hm : 1 ≤ m) (hi : i < 2 * m) :
    prefNat m i + elemNat m i = prefNat m (i + 1) ∨
      prefNat m i + elemNat m i = (2 * m + 1) + prefNat m (i + 1) := by
  by_cases h0 : i = 0
  · subst h0
    left
    have hcur : prefNat m 0 = 0 := by unfold prefNat; dsimp only []; rw [if_pos rfl]
    have he : elemNat m 0 = m := by unfold elemNat; dsimp only []; rw [if_pos rfl]
    have hnxt : prefNat m (0 + 1) = m := by
      unfold prefNat; dsimp only []; rw [if_neg (by omega), if_pos (by omega)]
    rw [hcur, he, hnxt]
    omega
  · by_cases h1 : i ≤ 2 * (m / 2)
    · have hsub1 : i + 1 - 2 = i - 1 := by omega
      by_cases hp1 : (i - 1) % 2 = 0
      · left
        have hcur : prefNat m i = m - (i - 1) / 2 := by
          unfold prefNat; dsimp only []; split_ifs <;> omega
        have he : elemNat m i = 2 * ((i - 1) / 2) + 1 := by
          unfold elemNat; dsimp only []; split_ifs <;> omega
        have hnxt : prefNat m (i + 1) = m + 1 + (i - 1) / 2 := by
          unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub1, if_pos hp1]
        rw [hcur, he, hnxt]
        omega
      · right
        have hcur : prefNat m i = m + 1 + (i - 1) / 2 := by
          unfold prefNat; dsimp only []; split_ifs <;> omega
        have he : elemNat m i = 2 * m - (2 * ((i - 1) / 2) + 1) := by
          unfold elemNat; dsimp only []; split_ifs <;> omega
        have hnxt : prefNat m (i + 1) = m - 1 - (i - 1) / 2 := by
          unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub1, if_neg hp1]
        rw [hcur, he, hnxt]
        omega
    · by_cases h2 : i ≤ 2 * m - 2
      · have hsub2 : i + 1 - (2 * (m / 2) + 2) = i - (2 * (m / 2) + 1) := by omega
        by_cases hp2 : (i - (2 * (m / 2) + 1)) % 2 = 0
        · left
          have hcur : prefNat m i = m - m / 2 - (i - (2 * (m / 2) + 1)) / 2 := by
            unfold prefNat; dsimp only []; split_ifs <;> omega
          have he : elemNat m i = 2 * m - 2 * (m - 1 - m / 2 - (i - (2 * (m / 2) + 1)) / 2) := by
            unfold elemNat; dsimp only []; split_ifs <;> omega
          have hnxt : prefNat m (i + 1) = 2 * m + 1 - (m - 1 - m / 2) + (i - (2 * (m / 2) + 1)) / 2 := by
            unfold prefNat; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub2, if_pos hp2]
          rw [hcur, he, hnxt]
          omega
        · right
          have hcur : prefNat m i = 2 * m + 1 - (m - 1 - m / 2) + (i - (2 * (m / 2) + 1)) / 2 := by
            unfold prefNat; dsimp only []; split_ifs <;> omega
          have he : elemNat m i = 2 * (m - 1 - m / 2 - (i - (2 * (m / 2) + 1)) / 2) := by
            unfold elemNat; dsimp only []; split_ifs <;> omega
          have hnxt : prefNat m (i + 1) = m - 1 - m / 2 - (i - (2 * (m / 2) + 1)) / 2 := by
            unfold prefNat; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub2, if_neg hp2]
          rw [hcur, he, hnxt]
          omega
      · right
        have hcur : prefNat m i = 1 := by unfold prefNat; dsimp only []; split_ifs <;> omega
        have he : elemNat m i = 2 * m := by unfold elemNat; dsimp only []; split_ifs <;> omega
        have hnxt : prefNat m (i + 1) = 0 := by unfold prefNat; dsimp only []; split_ifs <;> omega
        rw [hcur, he, hnxt]
        omega

def waleckiZMod (p m i : ℕ) : ZMod p :=
  ((elemNat m i : ℕ) : ZMod p)

lemma waleckiZMod_ne_zero {p m i : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) (hi : i < 2 * m) :
    waleckiZMod p m i ≠ 0 := by
  let _ : NeZero p := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := elemNat_bounds hm hi
  have hlt : elemNat m i < p := by omega
  intro h0
  have hv := congrArg ZMod.val h0
  have hval : elemNat m i = 0 := by
    simpa [waleckiZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using hv
  omega

lemma waleckiZMod_inj {p m i₁ i₂ : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m)
    (h₁ : i₁ < 2 * m) (h₂ : i₂ < 2 * m)
    (heq : waleckiZMod p m i₁ = waleckiZMod p m i₂) : i₁ = i₂ := by
  let _ : NeZero p := ⟨by omega⟩
  have hlt1 : elemNat m i₁ < p := by have := (elemNat_bounds hm h₁).2; omega
  have hlt2 : elemNat m i₂ < p := by have := (elemNat_bounds hm h₂).2; omega
  have hv := congrArg ZMod.val heq
  have hnat : elemNat m i₁ = elemNat m i₂ := by
    simpa [waleckiZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hv
  exact elemNat_inj hm h₁ h₂ hnat

lemma prefNat_cast_inj {p m n₁ n₂ : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m)
    (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m)
    (heq : ((prefNat m n₁ : ℕ) : ZMod p) = ((prefNat m n₂ : ℕ) : ZMod p)) : n₁ = n₂ := by
  let _ : NeZero p := ⟨by omega⟩
  have hlt1 : prefNat m n₁ < p := by have := prefNat_lt hm h1a h1b; omega
  have hlt2 : prefNat m n₂ < p := by have := prefNat_lt hm h2a h2b; omega
  have hv := congrArg ZMod.val heq
  have hnat : prefNat m n₁ = prefNat m n₂ := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hv
  exact prefNat_inj hm h1a h1b h2a h2b hnat

lemma prefNat_step_zmod {p m i : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) (hi : i < 2 * m) :
    ((prefNat m i : ℕ) : ZMod p) + waleckiZMod p m i = ((prefNat m (i + 1) : ℕ) : ZMod p) := by
  rcases prefNat_step_nat hm hi with hno | hwrap
  · have hc : ((prefNat m i + elemNat m i : ℕ) : ZMod p) = ((prefNat m (i + 1) : ℕ) : ZMod p) :=
      congrArg (fun k : ℕ => (k : ZMod p)) hno
    simpa [waleckiZMod, Nat.cast_add] using hc
  · have hwrap' : prefNat m i + elemNat m i = p + prefNat m (i + 1) := by omega
    have hc : ((prefNat m i + elemNat m i : ℕ) : ZMod p) = ((p + prefNat m (i + 1) : ℕ) : ZMod p) :=
      congrArg (fun k : ℕ => (k : ZMod p)) hwrap'
    simpa [waleckiZMod, Nat.cast_add] using hc

def waleckiSeqAux {α : Type*} (f : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | k + 1, i => f i :: waleckiSeqAux f k (i + 1)

lemma waleckiSeqAux_length {α : Type*} (f : ℕ → α) (k i : ℕ) :
    (waleckiSeqAux f k i).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [waleckiSeqAux, ih]

lemma waleckiSeqAux_take {α : Type*} (f : ℕ → α) (k n i : ℕ) (hn : n ≤ k) :
    (waleckiSeqAux f k i).take n = waleckiSeqAux f n i := by
  induction k generalizing n i with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [waleckiSeqAux, List.take]
      rw [ih n (i + 1) (by omega)]

lemma waleckiSeqAux_mem {α : Type*} (f : ℕ → α) (k i : ℕ) (x : α) :
    x ∈ waleckiSeqAux f k i ↔ ∃ j, j < k ∧ f (i + j) = x := by
  induction k generalizing i with
  | zero =>
    simp [waleckiSeqAux]
  | succ k ih =>
    simp only [waleckiSeqAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨j + 1, by omega, by ring_nf⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero =>
        left
        simp
      | succ j =>
        right
        refine ⟨j, by omega, ?_⟩
        congr 1
        omega

lemma waleckiSeqAux_nodup {α : Type*} (f : ℕ → α) (k i : ℕ)
    (hinj : ∀ a b, a < i + k → b < i + k → f a = f b → a = b) :
    (waleckiSeqAux f k i).Nodup := by
  induction k generalizing i with
  | zero =>
    simp [waleckiSeqAux]
  | succ k ih =>
    simp only [waleckiSeqAux, List.nodup_cons, waleckiSeqAux_mem]
    refine ⟨?_, ih (i + 1) (fun a b ha hb hab => hinj a b (by omega) (by omega) hab)⟩
    rintro ⟨j, hj, heq⟩
    have hidx := hinj (i + 1 + j) i (by omega) (by omega) heq
    omega

lemma waleckiSeqAux_sum (p m n i : ℕ) (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) (hbound : i + n ≤ 2 * m) :
    ((prefNat m i : ℕ) : ZMod p) + (waleckiSeqAux (waleckiZMod p m) n i).sum =
      ((prefNat m (i + n) : ℕ) : ZMod p) := by
  induction n generalizing i with
  | zero =>
    simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    rw [← add_assoc, prefNat_step_zmod hp_eq hm (by omega), ih (i + 1) (by omega)]
    congr 2
    omega

lemma list_take_append_ge {α : Type*} (l₁ l₂ : List α) (n : ℕ) (h : l₁.length ≤ n) :
    (l₁ ++ l₂).take n = l₁ ++ l₂.take (n - l₁.length) := by
  induction l₁ generalizing n with
  | nil => simp
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.cons_append, List.take, List.length_cons, Nat.succ_sub_succ] at h ⊢
      rw [ih n (by omega)]

lemma sum_toFinset_eq_sum {p : ℕ} (l : List (ZMod p)) (hl : l.Nodup) :
    (∑ x ∈ l.toFinset, x) = l.sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, List.sum_cons,
      Finset.sum_insert (by simpa [List.mem_toFinset] using hl.1), ih hl.2]

lemma nonzero_univ_sum_zero {p m : ℕ} [NeZero p] (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) :
    (∑ x ∈ ((Finset.univ : Finset (ZMod p)).erase 0), x) = 0 := by
  let full := waleckiSeqAux (waleckiZMod p m) (2 * m) 0
  have hnodup : full.Nodup :=
    waleckiSeqAux_nodup _ _ _ (fun a b ha hb hab => waleckiZMod_inj hp_eq hm (by omega) (by omega) hab)
  have hlen : full.length = 2 * m := waleckiSeqAux_length _ _ _
  let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hSub : full.toFinset ⊆ U := by
    intro y hy
    rw [List.mem_toFinset, waleckiSeqAux_mem] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    simp only [zero_add] at *
    exact Finset.mem_erase.mpr ⟨waleckiZMod_ne_zero hp_eq hm hj, Finset.mem_univ _⟩
  have hCardU : ((Finset.univ : Finset (ZMod p)).erase 0).card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hCardF : full.toFinset.card = 2 * m := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : full.toFinset = (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.eq_of_subset_of_card_le hSub (by omega)
  rw [← hEq, sum_toFinset_eq_sum full hnodup]
  have hs := waleckiSeqAux_sum p m (2 * m) 0 hp_eq hm (by omega)
  have hp0 : prefNat m 0 = 0 := by unfold prefNat; dsimp only []; rfl
  rw [hp0, Nat.cast_zero, zero_add, zero_add, prefNat_two_mul hm] at hs
  simpa using hs

lemma waleckiZMod_surj {p m : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m)
      (x : ZMod p) (hx : x ≠ 0) : ∃ i < 2 * m, waleckiZMod p m i = x := by
  let _ : NeZero p := ⟨by omega⟩
  let full := waleckiSeqAux (waleckiZMod p m) (2 * m) 0
  have hnodup : full.Nodup :=
    waleckiSeqAux_nodup _ _ _ (fun a b ha hb hab => waleckiZMod_inj hp_eq hm (by omega) (by omega) hab)
  have hlen : full.length = 2 * m := waleckiSeqAux_length _ _ _
  let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hSub : full.toFinset ⊆ U := by
    intro y hy
    rw [List.mem_toFinset, waleckiSeqAux_mem] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    simp only [zero_add] at *
    exact Finset.mem_erase.mpr ⟨waleckiZMod_ne_zero hp_eq hm hj, Finset.mem_univ _⟩
  have hCardU : U.card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hCardF : full.toFinset.card = 2 * m := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : full.toFinset = U := Finset.eq_of_subset_of_card_le hSub (by omega)
  have hxU : x ∈ full.toFinset := by
    rw [hEq]
    exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  rw [List.mem_toFinset, waleckiSeqAux_mem] at hxU
  obtain ⟨j, hj, heq⟩ := hxU
  exact ⟨j, hj, by simpa using heq⟩

lemma scale_zerofree_valid_ordering {p : ℕ} [Fact p.Prime] {C₀ C : Finset (ZMod p)}
    {l₀ : List (ZMod p)} (d : ZMod p) (hd : d ≠ 0)
    (hmem : ∀ x, x ∈ C₀ ↔ d * x ∈ C)
    (hvalid : Erdos475.IsValidOrdering C₀ l₀)
    (hzf : ∀ n ∈ Finset.Icc 1 l₀.length, (l₀.take n).sum ≠ 0) :
    Erdos475.IsValidOrdering C (l₀.map (fun x => d * x)) ∧
      ∀ n ∈ Finset.Icc 1 (l₀.map (fun x => d * x)).length,
        ((l₀.map (fun x => d * x)).take n).sum ≠ 0 := by
  obtain ⟨hnodup, hset, hprefix⟩ := hvalid
  have hinj : Function.Injective (fun x : ZMod p => d * x) := fun _ _ h => mul_left_cancel₀ hd h
  have hsum (w : List (ZMod p)) : (w.map (fun x => d * x)).sum = d * w.sum := by
    induction w with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨⟨hnodup.map hinj, ?_, ?_⟩, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply (hmem y).mp
      rw [← hset, List.mem_toFinset]
      exact hy
    · intro hx
      refine ⟨x / d, ?_, mul_div_cancel₀ x hd⟩
      rw [← List.mem_toFinset, hset, hmem, mul_div_cancel₀ _ hd]
      exact hx
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum, hsum] at h
    exact hprefix n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hd h)
  · intro n hn
    rw [List.length_map] at hn
    rw [← List.map_take, hsum]
    exact mul_ne_zero hd (hzf n hn)

def pSub3PairList (p m ip : ℕ) : List (ZMod p) :=
  waleckiSeqAux (waleckiZMod p m) (2 * m - 2 - ip) (ip + 2) ++
    waleckiSeqAux (waleckiZMod p m) ip 0

def idxPSub3 (m ip n : ℕ) : ℕ :=
  if n ≤ 2 * m - 2 - ip then ip + 2 + n else n - (2 * m - 2 - ip)

lemma pSub3PairList_take_sum (p m ip n : ℕ) (hp_eq : p = 2 * m + 1) (hm : 3 ≤ m)
    (_hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 2) :
    ((pSub3PairList p m ip).take n).sum =
      ((prefNat m (idxPSub3 m ip n) : ℕ) : ZMod p) - ((prefNat m (ip + 2) : ℕ) : ZMod p) := by
  have hm1 : 1 ≤ m := by omega
  unfold pSub3PairList idxPSub3
  have hlenB1 : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2 - ip) (ip + 2)).length = 2 * m - 2 - ip :=
    waleckiSeqAux_length _ _ _
  by_cases hle : n ≤ 2 * m - 2 - ip
  · rw [if_pos hle]
    rw [List.take_append_of_le_length (by omega), waleckiSeqAux_take _ (2 * m - 2 - ip) n (ip + 2) hle]
    have hs := waleckiSeqAux_sum p m n (ip + 2) hp_eq hm1 (by omega)
    exact eq_sub_of_add_eq' hs
  · rw [if_neg hle]
    rw [list_take_append_ge _ _ n (by omega), List.sum_append, hlenB1]
    rw [waleckiSeqAux_take _ ip (n - (2 * m - 2 - ip)) 0 (by omega)]
    have hs1 := waleckiSeqAux_sum p m (2 * m - 2 - ip) (ip + 2) hp_eq hm1 (by omega)
    have h2m : ip + 2 + (2 * m - 2 - ip) = 2 * m := by omega
    rw [h2m, prefNat_two_mul hm1] at hs1
    have hs1' : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2 - ip) (ip + 2)).sum =
        -((prefNat m (ip + 2) : ℕ) : ZMod p) := by
      have h0 : ((0 : ℕ) : ZMod p) = 0 := by simp
      rw [h0] at hs1
      exact eq_neg_of_add_eq_zero_right hs1
    have hs0 := waleckiSeqAux_sum p m (n - (2 * m - 2 - ip)) 0 hp_eq hm1 (by omega)
    have hp0 : prefNat m 0 = 0 := by unfold prefNat; dsimp only []; rfl
    rw [hp0, Nat.cast_zero, zero_add, zero_add] at hs0
    rw [hs1', hs0]
    ring

lemma odd_prime_zerofree_p_sub_three_pair (p m ip : ℕ) (hp_eq : p = 2 * m + 1) (hm : 3 ≤ m)
    (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m ip ∧ x ≠ waleckiZMod p m (ip + 1)) :
    ∃ l₀ : List (ZMod p),
      Erdos475.IsValidOrdering C₀ l₀ ∧
        ∀ n ∈ Finset.Icc 1 l₀.length, (l₀.take n).sum ≠ 0 := by
  let _ : NeZero p := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  let l₀ := pSub3PairList p m ip
  have hnodup1 : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2 - ip) (ip + 2)).Nodup :=
    waleckiSeqAux_nodup _ _ _ (fun a b ha hb hab => waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hab)
  have hnodup0 : (waleckiSeqAux (waleckiZMod p m) ip 0).Nodup :=
    waleckiSeqAux_nodup _ _ _ (fun a b ha hb hab => waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hab)
  have hnodup : l₀.Nodup := by
    dsimp only [l₀, pSub3PairList]
    rw [List.nodup_append]
    refine ⟨hnodup1, hnodup0, ?_⟩
    intro x hx y hy hxy
    rw [waleckiSeqAux_mem] at hx hy
    obtain ⟨j₁, hj₁, rfl⟩ := hx
    obtain ⟨j₀, hj₀, rfl⟩ := hy
    have hidx := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hxy
    omega
  have hlen : l₀.length = 2 * m - 2 := by
    dsimp only [l₀, pSub3PairList]
    rw [List.length_append, waleckiSeqAux_length, waleckiSeqAux_length]
    omega
  have hwip_ne0 : waleckiZMod p m ip ≠ 0 := waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hwip1_ne0 : waleckiZMod p m (ip + 1) ≠ 0 := waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hwip1_ne : waleckiZMod p m (ip + 1) ≠ waleckiZMod p m ip := by
    intro h
    have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h
    omega
  have hCEq : C₀ = (((Finset.univ : Finset (ZMod p)).erase 0).erase (waleckiZMod p m ip)).erase
      (waleckiZMod p m (ip + 1)) := by
    ext x
    simp only [hC₀, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hCardC : C₀.card = 2 * m - 2 := by
    rw [hCEq,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwip1_ne, Finset.mem_erase.mpr ⟨hwip1_ne0, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwip_ne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    omega
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [hC₀]
    dsimp only [l₀, pSub3PairList] at hx
    rw [List.mem_append, waleckiSeqAux_mem, waleckiSeqAux_mem] at hx
    rcases hx with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_, ?_⟩
      · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_, ?_⟩
      · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hCardL : l₀.toFinset.card = 2 * m - 2 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ := Finset.eq_of_subset_of_card_le hSub (by omega)
  refine ⟨l₀, ⟨hnodup, hEq, ?_⟩, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ hsum
    rw [hlen] at hn₁ hn₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
    rw [pSub3PairList_take_sum p m ip n₁ hp_eq hm hip1 hip2 h1a h1b,
        pSub3PairList_take_sum p m ip n₂ hp_eq hm hip1 hip2 h2a h2b] at hsum
    have hcast := sub_left_inj.mp hsum
    have hi1a : 1 ≤ idxPSub3 m ip n₁ := by unfold idxPSub3; split_ifs <;> omega
    have hi1b : idxPSub3 m ip n₁ ≤ 2 * m := by unfold idxPSub3; split_ifs <;> omega
    have hi2a : 1 ≤ idxPSub3 m ip n₂ := by unfold idxPSub3; split_ifs <;> omega
    have hi2b : idxPSub3 m ip n₂ ≤ 2 * m := by unfold idxPSub3; split_ifs <;> omega
    have hidx := prefNat_cast_inj hp_eq hm1 hi1a hi1b hi2a hi2b hcast
    unfold idxPSub3 at hidx
    split_ifs at hidx <;> omega
  · intro n hn
    rw [hlen] at hn
    obtain ⟨hna, hnb⟩ := Finset.mem_Icc.mp hn
    rw [pSub3PairList_take_sum p m ip n hp_eq hm hip1 hip2 hna hnb]
    intro h0
    have hcast := sub_eq_zero.mp h0
    have hia : 1 ≤ idxPSub3 m ip n := by unfold idxPSub3; split_ifs <;> omega
    have hib : idxPSub3 m ip n ≤ 2 * m := by unfold idxPSub3; split_ifs <;> omega
    have hidx := prefNat_cast_inj hp_eq hm1 hia hib (by omega) (by omega) hcast
    unfold idxPSub3 at hidx
    split_ifs at hidx <;> omega

lemma odd_prime_zerofree_p_sub_three (p m : ℕ) [Fact p.Prime] (hp_eq : p = 2 * m + 1) (hm : 3 ≤ m)
    (A : Finset (ZMod p)) (hcard : A.card + 3 = p) (hzero : (0 : ZMod p) ∉ A)
    (hsum_ne : (∑ x ∈ A, x) ≠ 0) :
    ∃ l : List (ZMod p),
      Erdos475.IsValidOrdering A l ∧
        ∀ n ∈ Finset.Icc 1 l.length, (l.take n).sum ≠ 0 := by
  let _ : NeZero p := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  let B : Finset (ZMod p) := Finset.univ \ insert 0 A
  have hBcard : B.card = 2 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hzero]
    omega
  obtain ⟨b, c, hbc, hB⟩ := Finset.card_eq_two.mp hBcard
  have hmemB (x : ZMod p) : x ∈ B ↔ x ≠ 0 ∧ x ∉ A := by simp [B]
  have hb : b ≠ 0 := ((hmemB b).mp (by rw [hB]; simp)).1
  have hc : c ≠ 0 := ((hmemB c).mp (by rw [hB]; simp)).1
  have hba : b ∉ A := ((hmemB b).mp (by rw [hB]; simp)).2
  have hca : c ∉ A := ((hmemB c).mp (by rw [hB]; simp)).2
  have hA (x : ZMod p) : x ∈ A ↔ x ≠ 0 ∧ x ≠ b ∧ x ≠ c := by
    have hx := hmemB x
    rw [hB] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    constructor
    · intro ha
      have hn : ¬(x = b ∨ x = c) := fun he => (hx.mp he).2 ha
      refine ⟨?_, fun he => hn (.inl he), fun he => hn (.inr he)⟩
      intro he; subst he; exact hzero ha
    · rintro ⟨hx0, hxb, hxc⟩
      by_contra ha
      rcases hx.mpr ⟨hx0, ha⟩ with he | he
      · exact hxb he
      · exact hxc he
  have hUnivPart : ((Finset.univ : Finset (ZMod p)).erase 0) = insert b (insert c A) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert, hA]
    by_cases hxb : x = b <;> by_cases hxc : x = c <;> simp_all
  have hbc_sum_ne : b + c ≠ 0 := by
    have h0 := nonzero_univ_sum_zero hp_eq hm1
    rw [hUnivPart,
      Finset.sum_insert (by simp [hbc, hba]),
      Finset.sum_insert hca] at h0
    intro hbc0
    rw [← add_assoc, hbc0, zero_add] at h0
    exact hsum_ne h0
  let u : ZMod p := c / b
  have hu0 : u ≠ 0 := div_ne_zero hc hb
  have hu1 : u ≠ 1 := by
    intro h
    have he' := (div_eq_iff hb).mp h
    exact hbc (by simpa using he'.symm)
  have hanti : 1 + u ≠ 0 := by
    intro h
    have hmul := congrArg (fun z : ZMod p => b * z) h
    simp only [u, mul_add, mul_one, mul_div_cancel₀ _ hb, mul_zero] at hmul
    exact hbc_sum_ne hmul
  let C : Finset (ZMod p) := Finset.univ.filter (fun x => b * x ∈ A)
  have hmemC (x : ZMod p) : x ∈ C ↔ b * x ∈ A := by simp [C]
  have heB (x y : ZMod p) : b * x = y ↔ x = y / b := by rw [eq_div_iff hb, mul_comm b x]
  have hC (x : ZMod p) : x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u := by
    rw [hmemC, hA]
    simp only [u, Ne, heB, zero_div, div_self hb]
  let d : ZMod p := -(1 + u)
  have hd : d ≠ 0 := neg_ne_zero.mpr hanti
  obtain ⟨i₁, hi₁, hw₁⟩ := waleckiZMod_surj hp_eq hm1 (1 / d) (div_ne_zero one_ne_zero hd)
  obtain ⟨i₂, hi₂, hw₂⟩ := waleckiZMod_surj hp_eq hm1 (u / d) (div_ne_zero hu0 hd)
  have hne_i : i₁ ≠ i₂ := by
    intro heq
    subst heq
    have hdiv : (1 : ZMod p) / d = u / d := hw₁.symm.trans hw₂
    have hmul := congrArg (fun z : ZMod p => z * d) hdiv
    simp only [div_mul_cancel₀ _ hd] at hmul
    exact hu1 hmul.symm
  let ip := min i₁ i₂
  let iq := max i₁ i₂
  have hlt : ip < iq := by
    rcases lt_trichotomy i₁ i₂ with h | h | h
    · simp [ip, iq, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
    · exact False.elim (hne_i h)
    · simp [ip, iq, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
  have hq_lt : iq < 2 * m := max_lt hi₁ hi₂
  have hip_lt : ip < 2 * m := lt_trans hlt hq_lt
  have hsum_zmod : waleckiZMod p m ip + waleckiZMod p m iq = ((2 * m : ℕ) : ZMod p) := by
    have hpair : waleckiZMod p m ip + waleckiZMod p m iq =
        waleckiZMod p m i₁ + waleckiZMod p m i₂ := by
      rcases le_total i₁ i₂ with h | h
      · simp [ip, iq, min_eq_left h, max_eq_right h]
      · simp [ip, iq, min_eq_right h, max_eq_left h, add_comm]
    have hneg1 : (1 : ZMod p) / d + u / d = -1 := by
      rw [← add_div]
      dsimp only [d]
      rw [div_neg, div_self hanti]
    have h2m_neg1 : ((2 * m : ℕ) : ZMod p) = -1 := by
      have hpcast : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
      have hpeq : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by simpa [hp_eq] using hpcast
      exact eq_neg_of_add_eq_zero_left (by simpa [Nat.cast_add] using hpeq)
    rw [hpair, hw₁, hw₂, hneg1, h2m_neg1]
  have hsum_nat : elemNat m ip + elemNat m iq = 2 * m := by
    obtain ⟨b1a, b1b⟩ := elemNat_bounds hm1 hip_lt
    obtain ⟨b2a, b2b⟩ := elemNat_bounds hm1 hq_lt
    have hcast : ((elemNat m ip + elemNat m iq : ℕ) : ZMod p) = ((2 * m : ℕ) : ZMod p) := by
      simpa [waleckiZMod, Nat.cast_add] using hsum_zmod
    have hv := congrArg ZMod.val hcast
    simp only [ZMod.val_natCast] at hv
    have h2m_mod : (2 * m) % p = 2 * m := Nat.mod_eq_of_lt (by omega)
    rw [h2m_mod] at hv
    by_cases hlt_p : elemNat m ip + elemNat m iq < p
    · rw [Nat.mod_eq_of_lt hlt_p] at hv
      exact hv
    · have hge_p : p ≤ elemNat m ip + elemNat m iq := by omega
      have hlt_sub : elemNat m ip + elemNat m iq - p < p := by omega
      rw [Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt hlt_sub] at hv
      omega
  obtain ⟨hip1, hip2, hiq_eq⟩ := elemNat_adj_of_sum_two_mul_any hm hlt hq_lt hsum_nat
  let C₀ : Finset (ZMod p) := Finset.univ.filter (fun x => d * x ∈ C)
  have hmem0 (x : ZMod p) : x ∈ C₀ ↔ d * x ∈ C := by simp [C₀]
  have heD (x y : ZMod p) : d * x = y ↔ x = y / d := by rw [eq_div_iff hd, mul_comm d x]
  have hpair_set (x : ZMod p) :
      (x ≠ 1 / d ∧ x ≠ u / d) ↔ (x ≠ waleckiZMod p m ip ∧ x ≠ waleckiZMod p m (ip + 1)) := by
    rw [← hw₁, ← hw₂, ← hiq_eq]
    rcases le_total i₁ i₂ with h | h
    · simp [ip, iq, min_eq_left h, max_eq_right h]
    · simp [ip, iq, min_eq_right h, max_eq_left h, and_comm]
  have hC₀ (x : ZMod p) :
      x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m ip ∧ x ≠ waleckiZMod p m (ip + 1) := by
    rw [hmem0, hC]
    simp only [Ne, heD, zero_div]
    exact and_congr_right' (by simpa only [Ne] using hpair_set x)
  obtain ⟨l₀, hvalid₀, hzf₀⟩ := odd_prime_zerofree_p_sub_three_pair p m ip hp_eq hm hip1 hip2 C₀ hC₀
  obtain ⟨hvalidC, hzfC⟩ := scale_zerofree_valid_ordering d hd hmem0 hvalid₀ hzf₀
  exact ⟨(l₀.map (fun x => d * x)).map (fun x => b * x),
    scale_zerofree_valid_ordering b hb hmemC hvalidC hzfC⟩

lemma card_two_zerofree_ordering {p : ℕ} (A : Finset (ZMod p))
    (hcard : A.card = 2) (hzero : (0 : ZMod p) ∉ A) (hsum_ne : (∑ x ∈ A, x) ≠ 0) :
    ∃ l : List (ZMod p),
      Erdos475.IsValidOrdering A l ∧
        ∀ n ∈ Finset.Icc 1 l.length, (l.take n).sum ≠ 0 := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha0 : a ≠ 0 := fun h => hzero (by simp [h])
  have hb0 : b ≠ 0 := fun h => hzero (by simp [h])
  have hab_sum : a + b ≠ 0 := by simpa [Finset.sum_pair hab] using hsum_ne
  refine ⟨[a, b], ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [hab]
  · ext x; simp
  · intro n₁ hn₁ n₂ hn₂ h
    simp only [List.length_cons, List.length_nil] at hn₁ hn₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
    rcases (by omega : n₁ = 1 ∨ n₁ = 2) with rfl | rfl <;>
      rcases (by omega : n₂ = 1 ∨ n₂ = 2) with rfl | rfl
    · rfl
    · simp only [List.take, List.sum_cons, List.sum_nil, add_zero] at h
      have h' : a + 0 = a + b := by simpa using h
      exact False.elim (hb0 (add_left_cancel h').symm)
    · simp only [List.take, List.sum_cons, List.sum_nil, add_zero] at h
      have h' : a + b = a + 0 := by simpa using h
      exact False.elim (hb0 (add_left_cancel h'))
    · rfl
  · intro n hn
    simp only [List.length_cons, List.length_nil] at hn
    obtain ⟨hna, hnb⟩ := Finset.mem_Icc.mp hn
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · simpa [List.take] using ha0
    · simpa [List.take, add_assoc] using hab_sum

theorem erdos_475_zerofree_t_eq_p_sub_three :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 3 = p → (0 : ZMod p) ∉ A → (∑ x ∈ A, x) ≠ 0 →
        ∃ l : List (ZMod p),
          Erdos475.IsValidOrdering A l ∧
            ∀ m ∈ Finset.Icc 1 l.length, (l.take m).sum ≠ 0 := by
  intro p hp A hcard hzero hsum_ne
  have hp2 : 2 ≤ p := hp.two_le
  have hmod : p = 2 ∨ p % 2 = 1 := by
    by_cases he2 : p = 2
    · exact Or.inl he2
    · right
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
  by_cases hp6 : p ≤ 6
  · rcases hmod with rfl | hodd
    · omega
    · rcases (by omega : p = 3 ∨ p = 5) with rfl | rfl
      · have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hA0
        simp at hsum_ne
      · exact card_two_zerofree_ordering A (by omega) hzero hsum_ne
  · rcases hmod with rfl | hodd
    · omega
    · exact @odd_prime_zerofree_p_sub_three p (p / 2) ⟨hp⟩ (by omega) (by omega) A hcard hzero hsum_ne
