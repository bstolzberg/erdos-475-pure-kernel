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
# All-Primes One-Complement Valid Ordering (`t = p - 2`)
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

lemma elemNat_one {m : ℕ} (hm : 2 ≤ m) : elemNat m 1 = 1 := by
  unfold elemNat
  dsimp only []
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]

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

def pSub2List (p m : ℕ) : List (ZMod p) :=
  waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2 ++ [waleckiZMod p m 0]

def idxPSub2 (m n : ℕ) : ℕ :=
  if n ≤ 2 * m - 2 then n + 2 else 1

lemma pSub2List_take_sum (p m n : ℕ) (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 1) :
    ((pSub2List p m).take n).sum =
      ((prefNat m (idxPSub2 m n) : ℕ) : ZMod p) - ((prefNat m 2 : ℕ) : ZMod p) := by
  have hm1 : 1 ≤ m := by omega
  unfold pSub2List idxPSub2
  have hlenB1 : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2).length = 2 * m - 2 :=
    waleckiSeqAux_length _ _ _
  by_cases hle : n ≤ 2 * m - 2
  · rw [if_pos hle]
    have htake : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2 ++ [waleckiZMod p m 0]).take n =
        (waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2).take n := by
      exact List.take_append_of_le_length (by omega)
    rw [htake, waleckiSeqAux_take _ (2 * m - 2) n 2 hle]
    have hs := waleckiSeqAux_sum p m n 2 hp_eq hm1 (by omega)
    have hadd : 2 + n = n + 2 := by omega
    rw [hadd] at hs
    exact eq_sub_of_add_eq' hs
  · rw [if_neg hle]
    have hneq : n = 2 * m - 1 := by omega
    subst hneq
    have hlenAll : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2 ++ [waleckiZMod p m 0]).length =
        2 * m - 1 := by
      rw [List.length_append, hlenB1, List.length_singleton]
      omega
    rw [List.take_of_length_le (by omega), List.sum_append, List.sum_singleton]
    have hs := waleckiSeqAux_sum p m (2 * m - 2) 2 hp_eq hm1 (by omega)
    have h2m : 2 + (2 * m - 2) = 2 * m := by omega
    rw [h2m, prefNat_two_mul hm1] at hs
    have hs' : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2).sum = -((prefNat m 2 : ℕ) : ZMod p) := by
      have h0 : ((0 : ℕ) : ZMod p) = 0 := by simp
      rw [h0] at hs
      exact eq_neg_of_add_eq_zero_right hs
    have hw0 : waleckiZMod p m 0 = ((prefNat m 1 : ℕ) : ZMod p) := by
      have he0 : elemNat m 0 = m := by unfold elemNat; dsimp only []; rw [if_pos rfl]
      have hp1 : prefNat m 1 = m := by
        unfold prefNat; dsimp only []; rw [if_neg (by omega), if_pos rfl]
      simp [waleckiZMod, he0, hp1]
    rw [hs', hw0]
    ring

lemma odd_prime_p_sub_two_norm (p m : ℕ) (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (C : Finset (ZMod p)) (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : NeZero p := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let l := pSub2List p m
  have hnodupB1 : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2).Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    exact waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hab
  have hnodup : l.Nodup := by
    dsimp only [l, pSub2List]
    rw [List.nodup_append]
    refine ⟨hnodupB1, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    subst hy
    rw [waleckiSeqAux_mem] at hx
    obtain ⟨j, hj, hj_eq⟩ := hx
    have hidx := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) (hj_eq.trans hxy)
    omega
  have hlen : l.length = 2 * m - 1 := by
    dsimp only [l, pSub2List]
    rw [List.length_append, waleckiSeqAux_length, List.length_singleton]
    omega
  have hw1 : waleckiZMod p m 1 = 1 := by
    simp [waleckiZMod, elemNat_one hm2]
  have h1ne0 : (1 : ZMod p) ≠ 0 := by
    rw [← hw1]
    exact waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hCEq : C = ((Finset.univ : Finset (ZMod p)).erase 0).erase 1 := by
    ext x
    simp only [hC, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hCardC : C.card = 2 * m - 1 := by
    rw [hCEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hSubLC : l.toFinset ⊆ C := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [hC]
    dsimp only [l, pSub2List] at hx
    rw [List.mem_append, List.mem_singleton, waleckiSeqAux_mem] at hx
    rcases hx with ⟨j, hj, rfl⟩ | rfl
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_⟩
      intro h1
      rw [← hw1] at h1
      have hidx := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h1
      omega
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_⟩
      intro h1
      rw [← hw1] at h1
      have hidx := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h1
      omega
  have hCardL : l.toFinset.card = 2 * m - 1 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEqLC : l.toFinset = C :=
    Finset.eq_of_subset_of_card_le hSubLC (by omega)
  refine ⟨l, hnodup, hEqLC, ?_⟩
  intro n₁ hn₁ n₂ hn₂ hsum
  rw [hlen] at hn₁ hn₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
  rw [pSub2List_take_sum p m n₁ hp_eq hm h1a h1b,
      pSub2List_take_sum p m n₂ hp_eq hm h2a h2b] at hsum
  have hcast : ((prefNat m (idxPSub2 m n₁) : ℕ) : ZMod p) =
      ((prefNat m (idxPSub2 m n₂) : ℕ) : ZMod p) := sub_left_inj.mp hsum
  have hi1a : 1 ≤ idxPSub2 m n₁ := by unfold idxPSub2; split_ifs <;> omega
  have hi1b : idxPSub2 m n₁ ≤ 2 * m := by unfold idxPSub2; split_ifs <;> omega
  have hi2a : 1 ≤ idxPSub2 m n₂ := by unfold idxPSub2; split_ifs <;> omega
  have hi2b : idxPSub2 m n₂ ≤ 2 * m := by unfold idxPSub2; split_ifs <;> omega
  have hidx := prefNat_cast_inj hp_eq hm1 hi1a hi1b hi2a hi2b hcast
  unfold idxPSub2 at hidx
  split_ifs at hidx <;> omega

lemma odd_prime_p_sub_two (p m : ℕ) [Fact p.Prime] (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (A : Finset (ZMod p)) (hcard : A.card + 2 = p) (hzero : (0 : ZMod p) ∉ A) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  let B : Finset (ZMod p) := Finset.univ \ insert 0 A
  have hBcard : B.card = 1 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hzero]
    omega
  obtain ⟨b, hB⟩ := Finset.card_eq_one.mp hBcard
  have hmemB (x : ZMod p) : x ∈ B ↔ x ≠ 0 ∧ x ∉ A := by simp [B]
  have hb : b ≠ 0 := ((hmemB b).mp (by rw [hB]; simp)).1
  have hA (x : ZMod p) : x ∈ A ↔ x ≠ 0 ∧ x ≠ b := by
    have hx := hmemB x
    rw [hB, Finset.mem_singleton] at hx
    constructor
    · intro ha
      refine ⟨?_, fun hxb => (hx.mp hxb).2 ha⟩
      intro hx0; subst hx0; exact hzero ha
    · rintro ⟨hx0, hxb⟩
      by_contra ha
      exact hxb (hx.mpr ⟨hx0, ha⟩)
  let C : Finset (ZMod p) := Finset.univ.filter (fun x => b * x ∈ A)
  have hC (x : ZMod p) : x ∈ C ↔ b * x ∈ A := by simp [C]
  have he (x y : ZMod p) : b * x = y ↔ x = y / b := by
    rw [eq_div_iff hb, mul_comm b x]
  have hnorm (x : ZMod p) : x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 := by
    rw [hC, hA]
    simp only [Ne, he, zero_div, div_self hb]
  obtain ⟨l, hnodup, hset, hprefix⟩ := odd_prime_p_sub_two_norm p m hp_eq hm C hnorm
  have hinj : Function.Injective (fun x : ZMod p => b * x) := fun _ _ h => mul_left_cancel₀ hb h
  have hsum (w : List (ZMod p)) : (w.map (fun x => b * x)).sum = b * w.sum := by
    induction w with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l.map (fun x => b * x), hnodup.map hinj, ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply (hC y).mp
      rw [← hset, List.mem_toFinset]
      exact hy
    · intro hx
      refine ⟨x / b, ?_, mul_div_cancel₀ x hb⟩
      rw [← List.mem_toFinset, hset, hC, mul_div_cancel₀ _ hb]
      exact hx
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum, hsum] at h
    exact hprefix n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hb h)

private theorem erdos_475_t_eq_p_sub_two_plain :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 2 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  intro p hp A hcard hzero
  by_cases hp5 : p ≤ 5
  · obtain ⟨l, hl⟩ := Erdos475.erdos_475.variants.card_le_three A hzero (by omega)
    exact ⟨l, (Erdos475.validOrdering_iff_isValidOrdering A l).mp hl⟩
  · have hmod : p % 2 = 1 := by
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    exact @odd_prime_p_sub_two p (p / 2) ⟨hp⟩ (by omega) (by omega) A hcard hzero

private lemma odd_prime_zerofree_p_sub_two_norm (p m : ℕ) (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (C : Finset (ZMod p)) (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1) :
    ∃ l : List (ZMod p),
      Erdos475.IsValidOrdering C l ∧
      ∀ n ∈ Finset.Icc 1 l.length, (l.take n).sum ≠ 0 := by
  have hm1 : 1 ≤ m := by omega
  let l := pSub2List p m
  have hlen : l.length = 2 * m - 1 := by
    dsimp only [l, pSub2List]
    rw [List.length_append, waleckiSeqAux_length, List.length_singleton]
    omega
  have hnodupB1 : (waleckiSeqAux (waleckiZMod p m) (2 * m - 2) 2).Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    exact waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hab
  have hnodup : l.Nodup := by
    dsimp only [l, pSub2List]
    rw [List.nodup_append]
    refine ⟨hnodupB1, List.nodup_singleton _, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    subst hy
    rw [waleckiSeqAux_mem] at hx
    obtain ⟨j, hj, hj_eq⟩ := hx
    have hidx := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) (hj_eq.trans hxy)
    omega
  let _ : NeZero p := ⟨by omega⟩
  have hw1 : waleckiZMod p m 1 = 1 := by simp [waleckiZMod, elemNat_one hm]
  have h1ne0 : (1 : ZMod p) ≠ 0 := by rw [← hw1]; exact waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hCEq : C = ((Finset.univ : Finset (ZMod p)).erase 0).erase 1 := by
    ext x; simp only [hC, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
  have hCardC : C.card = 2 * m - 1 := by
    rw [hCEq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hSubLC : l.toFinset ⊆ C := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [hC]
    dsimp only [l, pSub2List] at hx
    rw [List.mem_append, List.mem_singleton, waleckiSeqAux_mem] at hx
    rcases hx with ⟨j, hj, rfl⟩ | rfl
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), fun h1 => ?_⟩
      rw [← hw1] at h1; have hidx := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h1; omega
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), fun h1 => ?_⟩
      rw [← hw1] at h1; have hidx := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h1; omega
  have hCardL : l.toFinset.card = 2 * m - 1 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEqLC : l.toFinset = C := Finset.eq_of_subset_of_card_le hSubLC (by omega)
  refine ⟨l, ⟨hnodup, hEqLC, ?_⟩, ?_⟩
  · intro n₁ hn₁ n₂ hn₂ hsum
    rw [hlen] at hn₁ hn₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
    rw [pSub2List_take_sum p m n₁ hp_eq hm h1a h1b, pSub2List_take_sum p m n₂ hp_eq hm h2a h2b] at hsum
    have hcast : ((prefNat m (idxPSub2 m n₁) : ℕ) : ZMod p) = ((prefNat m (idxPSub2 m n₂) : ℕ) : ZMod p) :=
      sub_left_inj.mp hsum
    have hi1a : 1 ≤ idxPSub2 m n₁ := by unfold idxPSub2; split_ifs <;> omega
    have hi1b : idxPSub2 m n₁ ≤ 2 * m := by unfold idxPSub2; split_ifs <;> omega
    have hi2a : 1 ≤ idxPSub2 m n₂ := by unfold idxPSub2; split_ifs <;> omega
    have hi2b : idxPSub2 m n₂ ≤ 2 * m := by unfold idxPSub2; split_ifs <;> omega
    have hidx := prefNat_cast_inj hp_eq hm1 hi1a hi1b hi2a hi2b hcast
    unfold idxPSub2 at hidx; split_ifs at hidx <;> omega
  · intro n hn hzeroSum
    rw [hlen] at hn
    obtain ⟨hna, hnb⟩ := Finset.mem_Icc.mp hn
    rw [pSub2List_take_sum p m n hp_eq hm hna hnb] at hzeroSum
    have hcast : ((prefNat m (idxPSub2 m n) : ℕ) : ZMod p) = ((prefNat m 2 : ℕ) : ZMod p) :=
      sub_eq_zero.mp hzeroSum
    have hia : 1 ≤ idxPSub2 m n := by unfold idxPSub2; split_ifs <;> omega
    have hib : idxPSub2 m n ≤ 2 * m := by unfold idxPSub2; split_ifs <;> omega
    have hidx := prefNat_cast_inj hp_eq hm1 hia hib (by omega) (by omega) hcast
    unfold idxPSub2 at hidx; split_ifs at hidx <;> omega

private lemma odd_prime_zerofree_p_sub_two (p m : ℕ) [Fact p.Prime] (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (A : Finset (ZMod p)) (hcard : A.card + 2 = p) (hzero : (0 : ZMod p) ∉ A) :
    ∃ l : List (ZMod p),
      Erdos475.IsValidOrdering A l ∧
      ∀ n ∈ Finset.Icc 1 l.length, (l.take n).sum ≠ 0 := by
  let B : Finset (ZMod p) := Finset.univ \ insert 0 A
  have hBcard : B.card = 1 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hzero]
    omega
  obtain ⟨b, hB⟩ := Finset.card_eq_one.mp hBcard
  have hmemB (x : ZMod p) : x ∈ B ↔ x ≠ 0 ∧ x ∉ A := by simp [B]
  have hb : b ≠ 0 := ((hmemB b).mp (by rw [hB]; simp)).1
  have hA (x : ZMod p) : x ∈ A ↔ x ≠ 0 ∧ x ≠ b := by
    have hx := hmemB x
    rw [hB, Finset.mem_singleton] at hx
    constructor
    · intro ha
      refine ⟨fun hx0 => hzero (hx0 ▸ ha), fun hxb => (hx.mp hxb).2 ha⟩
    · rintro ⟨hx0, hxb⟩; by_contra ha; exact hxb (hx.mpr ⟨hx0, ha⟩)
  let C : Finset (ZMod p) := Finset.univ.filter (fun x => b * x ∈ A)
  have hC (x : ZMod p) : x ∈ C ↔ b * x ∈ A := by simp [C]
  have he (x y : ZMod p) : b * x = y ↔ x = y / b := by rw [eq_div_iff hb, mul_comm b x]
  have hnorm (x : ZMod p) : x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 := by
    rw [hC, hA]; simp only [Ne, he, zero_div, div_self hb]
  obtain ⟨l, ⟨hnodup, hset, hprefix⟩, hzf⟩ := odd_prime_zerofree_p_sub_two_norm p m hp_eq hm C hnorm
  have hinj : Function.Injective (fun x : ZMod p => b * x) := fun _ _ h => mul_left_cancel₀ hb h
  have hsum (w : List (ZMod p)) : (w.map (fun x => b * x)).sum = b * w.sum := by
    induction w with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l.map (fun x => b * x), ⟨hnodup.map hinj, ?_, ?_⟩, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩; apply (hC y).mp; rw [← hset, List.mem_toFinset]; exact hy
    · intro hx; refine ⟨x / b, ?_, mul_div_cancel₀ x hb⟩
      rw [← List.mem_toFinset, hset, hC, mul_div_cancel₀ _ hb]; exact hx
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum, hsum] at h
    exact hprefix n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hb h)
  · intro n hn h0
    rw [List.length_map] at hn
    rw [← List.map_take, hsum] at h0
    rcases mul_eq_zero.mp h0 with hb0 | hs0
    · exact hb hb0
    · exact hzf n hn hs0

theorem erdos_475_zerofree_t_eq_p_sub_two :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 2 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p),
          Erdos475.IsValidOrdering A l ∧
          ∀ n ∈ Finset.Icc 1 l.length, (l.take n).sum ≠ 0 := by
  intro p hp A hcard hzero
  have _unused := @erdos_475_t_eq_p_sub_two_plain
  by_cases hp3 : p ≤ 3
  · have hp23 : p = 2 ∨ p = 3 := by
      have hge2 : 2 ≤ p := hp.two_le
      omega
    rcases hp23 with rfl | rfl
    · have h0 : A.card = 0 := by omega
      have hEmpty : A = ∅ := Finset.card_eq_zero.mp h0
      subst hEmpty
      refine ⟨[], ⟨List.nodup_nil, by simp, ?_⟩, ?_⟩
      · intro m hm; simp at hm
      · intro n hn; simp at hn
    · have h1 : A.card = 1 := by omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have ha0 : a ≠ 0 := fun h => hzero (by simp [h])
      refine ⟨[a], ⟨List.nodup_singleton a, by simp, ?_⟩, ?_⟩
      · intro m hm n hn _
        simp only [List.length_singleton, Finset.mem_Icc] at hm hn
        omega
      · intro n hn
        simp only [List.length_singleton, Finset.mem_Icc] at hn
        have hn1 : n = 1 := by omega
        subst hn1
        simpa using ha0
  · have hmod : p % 2 = 1 := by
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    exact @odd_prime_zerofree_p_sub_two p (p / 2) ⟨hp⟩ (by omega) (by omega) A hcard hzero
