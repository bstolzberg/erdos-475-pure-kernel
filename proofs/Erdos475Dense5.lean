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
# World-First All-Primes Single-Antipodal Four-Deleted Valid Ordering (`t = p - 5`, `K5b`)
-/

set_option maxHeartbeats 1200000
set_option linter.style.namespace false
set_option linter.deprecated false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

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
  unfold elemNat; dsimp only []; split_ifs <;> omega

lemma elemNat_inj {m i₁ i₂ : ℕ} (hm : 1 ≤ m) (h₁ : i₁ < 2 * m) (h₂ : i₂ < 2 * m)
    (heq : elemNat m i₁ = elemNat m i₂) : i₁ = i₂ := by
  unfold elemNat at heq; dsimp only [] at heq; split_ifs at heq <;> omega

lemma elemNat_zero (m : ℕ) : elemNat m 0 = m := by
  unfold elemNat; dsimp only []; rw [if_pos rfl]

lemma elemNat_last {m : ℕ} (hm : 2 ≤ m) : elemNat m (2 * m - 1) = 2 * m := by
  unfold elemNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma elemNat_adj_of_sum_two_mul_any {m ip iq : ℕ} (hm : 5 ≤ m)
    (hlt : ip < iq) (hq : iq < 2 * m)
    (hsum : elemNat m ip + elemNat m iq = 2 * m) :
    1 ≤ ip ∧ ip ≤ 2 * m - 3 ∧ ip % 2 = 1 ∧ iq = ip + 1 := by
  unfold elemNat at hsum; dsimp only [] at hsum; split_ifs at hsum <;> omega

lemma elemNat_mirror_or_zero_mid {m c₁ c₂ : ℕ} (hm : 5 ≤ m)
    (hlt : c₁ < c₂) (hc₂ : c₂ < 2 * m)
    (hsum : elemNat m c₁ + elemNat m c₂ = 2 * m + 1) :
    (c₁ = 0 ∧ c₂ = m) ∨ (1 ≤ c₁ ∧ c₁ ≤ m - 1 ∧ c₂ = 2 * m - c₁) := by
  by_cases hc0 : c₁ = 0
  · left
    refine ⟨hc0, ?_⟩
    subst hc0
    unfold elemNat at hsum; dsimp only [] at hsum; split_ifs at hsum <;> omega
  · right
    have hc1_pos : 1 ≤ c₁ := by omega
    have hc1_le : c₁ ≤ m - 1 := by
      unfold elemNat at hsum; dsimp only [] at hsum; split_ifs at hsum <;> omega
    have hc2_eq : c₂ = 2 * m - c₁ := by
      unfold elemNat at hsum; dsimp only [] at hsum; split_ifs at hsum <;> omega
    exact ⟨hc1_pos, hc1_le, hc2_eq⟩

lemma elemNat_odd_pair_sum {m k : ℕ} (hm : 5 ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 3) (hodd : k % 2 = 1) :
    elemNat m k + elemNat m (k + 1) = 2 * m := by
  by_cases h1 : k ≤ 2 * (m / 2)
  · have hd1 : (k + 1 - 1) / 2 = (k - 1) / 2 := by omega
    have he1 : elemNat m k = 2 * ((k - 1) / 2) + 1 := by
      unfold elemNat; dsimp only []
      rw [if_neg (by omega), if_pos h1, if_pos (by omega)]
    have he2 : elemNat m (k + 1) = 2 * m - (2 * ((k + 1 - 1) / 2) + 1) := by
      unfold elemNat; dsimp only []
      rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    rw [he1, he2, hd1]; omega
  · have hd2 : (k + 1 - (2 * (m / 2) + 1)) / 2 = (k - (2 * (m / 2) + 1)) / 2 := by omega
    have he1 : elemNat m k = 2 * m - 2 * (m - 1 - m / 2 - (k - (2 * (m / 2) + 1)) / 2) := by
      unfold elemNat; dsimp only []
      rw [if_neg (by omega), if_neg h1, if_pos (by omega), if_pos (by omega)]
    have he2 : elemNat m (k + 1) = 2 * (m - 1 - m / 2 - (k + 1 - (2 * (m / 2) + 1)) / 2) := by
      unfold elemNat; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    rw [he1, he2, hd2]; omega

lemma elemNat_even_nonseam_pair_sum {m k : ℕ} (hm : 5 ≤ m)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * m - 2) (heven : k % 2 = 0) (hnseam : k ≠ 2 * (m / 2)) :
    elemNat m k + elemNat m (k + 1) = 2 * m + 2 := by
  by_cases hlast : k = 2 * m - 2
  · subst hlast
    have he1 : elemNat m (2 * m - 2) = 2 := by
      unfold elemNat; dsimp only []; split_ifs <;> omega
    have he2 : elemNat m (2 * m - 2 + 1) = 2 * m := by
      have hr : 2 * m - 2 + 1 = 2 * m - 1 := by omega
      rw [hr, elemNat_last (by omega)]
    rw [he1, he2]; omega
  · by_cases h1 : k < 2 * (m / 2)
    · have hd1 : (k + 1 - 1) / 2 = (k - 1) / 2 + 1 := by omega
      have he1 : elemNat m k = 2 * m - (2 * ((k - 1) / 2) + 1) := by
        unfold elemNat; dsimp only []
        rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have he2 : elemNat m (k + 1) = 2 * ((k + 1 - 1) / 2) + 1 := by
        unfold elemNat; dsimp only []
        rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      rw [he1, he2, hd1]; omega
    · have hgt : 2 * (m / 2) + 2 ≤ k := by omega
      have hd2 : (k + 1 - (2 * (m / 2) + 1)) / 2 = (k - (2 * (m / 2) + 1)) / 2 + 1 := by omega
      have he1 : elemNat m k = 2 * (m - 1 - m / 2 - (k - (2 * (m / 2) + 1)) / 2) := by
        unfold elemNat; dsimp only []
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have he2 : elemNat m (k + 1) = 2 * m - 2 * (m - 1 - m / 2 - (k + 1 - (2 * (m / 2) + 1)) / 2) := by
        unfold elemNat; dsimp only []
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      rw [he1, he2, hd2]; omega

lemma elemNat_seam_pair_sum {m : ℕ} (hm : 5 ≤ m) :
    elemNat m (2 * (m / 2)) + elemNat m (2 * (m / 2) + 1) = 2 * m + 3 := by
  have hdiv : (2 * (m / 2) - 1) / 2 = m / 2 - 1 := by omega
  have he1 : elemNat m (2 * (m / 2)) = 2 * m - (2 * ((2 * (m / 2) - 1) / 2) + 1) := by
    unfold elemNat; dsimp only []
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
  have hsub : (2 * (m / 2) + 1) - (2 * (m / 2) + 1) = 0 := by omega
  have he2 : elemNat m (2 * (m / 2) + 1) = 2 * m - 2 * (m - 1 - m / 2) := by
    unfold elemNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub, if_pos rfl]
    simp
  rw [he1, hdiv, he2]; omega

lemma prefNat_lt {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m) :
    prefNat m n < 2 * m + 1 := by
  unfold prefNat; dsimp only []; split_ifs <;> omega

lemma prefNat_two_mul {m : ℕ} (hm : 1 ≤ m) : prefNat m (2 * m) = 0 := by
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma prefNat_inj {m n₁ n₂ : ℕ} (hm : 1 ≤ m)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m)
    (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m)
    (heq : prefNat m n₁ = prefNat m n₂) : n₁ = n₂ := by
  unfold prefNat at heq; dsimp only [] at heq; split_ifs at heq <;> omega

lemma prefNat_eq_two_mul_imp {m w : ℕ} (hm : 5 ≤ m)
    (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m) (heq : prefNat m w = 2 * m) :
    w = 2 * m - 2 := by
  unfold prefNat at heq; dsimp only [] at heq; split_ifs at heq <;> omega

lemma prefNat_eq_two_mul_sub_one_imp {m w : ℕ} (hm : 5 ≤ m)
    (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m) (heq : prefNat m w = 2 * m - 1) :
    w = 2 * m - 4 := by
  unfold prefNat at heq; dsimp only [] at heq; split_ifs at heq <;> omega

lemma prefNat_eq_one_imp {m w : ℕ} (hm : 5 ≤ m)
    (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m) (heq : prefNat m w = 1) :
    w = 2 * m - 1 := by
  unfold prefNat at heq; dsimp only [] at heq; split_ifs at heq <;> omega

lemma prefNat_step_nat {m i : ℕ} (hm : 1 ≤ m) (hi : i < 2 * m) :
    prefNat m i + elemNat m i = prefNat m (i + 1) ∨
      prefNat m i + elemNat m i = (2 * m + 1) + prefNat m (i + 1) := by
  by_cases h0 : i = 0
  · subst h0; left
    have hcur : prefNat m 0 = 0 := by unfold prefNat; dsimp only []; rw [if_pos rfl]
    have he : elemNat m 0 = m := elemNat_zero m
    have hnxt : prefNat m (0 + 1) = m := by
      unfold prefNat; dsimp only []; rw [if_neg (by omega), if_pos (by omega)]
    rw [hcur, he, hnxt]; omega
  · by_cases h1 : i ≤ 2 * (m / 2)
    · have hsub1 : i + 1 - 2 = i - 1 := by omega
      by_cases hp1 : (i - 1) % 2 = 0
      · left
        have hcur : prefNat m i = m - (i - 1) / 2 := by unfold prefNat; dsimp only []; split_ifs <;> omega
        have he : elemNat m i = 2 * ((i - 1) / 2) + 1 := by unfold elemNat; dsimp only []; split_ifs <;> omega
        have hnxt : prefNat m (i + 1) = m + 1 + (i - 1) / 2 := by
          unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub1, if_pos hp1]
        rw [hcur, he, hnxt]; omega
      · right
        have hcur : prefNat m i = m + 1 + (i - 1) / 2 := by unfold prefNat; dsimp only []; split_ifs <;> omega
        have he : elemNat m i = 2 * m - (2 * ((i - 1) / 2) + 1) := by unfold elemNat; dsimp only []; split_ifs <;> omega
        have hnxt : prefNat m (i + 1) = m - 1 - (i - 1) / 2 := by
          unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub1, if_neg hp1]
        rw [hcur, he, hnxt]; omega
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
          rw [hcur, he, hnxt]; omega
        · right
          have hcur : prefNat m i = 2 * m + 1 - (m - 1 - m / 2) + (i - (2 * (m / 2) + 1)) / 2 := by
            unfold prefNat; dsimp only []; split_ifs <;> omega
          have he : elemNat m i = 2 * (m - 1 - m / 2 - (i - (2 * (m / 2) + 1)) / 2) := by
            unfold elemNat; dsimp only []; split_ifs <;> omega
          have hnxt : prefNat m (i + 1) = m - 1 - m / 2 - (i - (2 * (m / 2) + 1)) / 2 := by
            unfold prefNat; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub2, if_neg hp2]
          rw [hcur, he, hnxt]; omega
      · right
        have hcur : prefNat m i = 1 := by unfold prefNat; dsimp only []; split_ifs <;> omega
        have he : elemNat m i = 2 * m := by unfold elemNat; dsimp only []; split_ifs <;> omega
        have hnxt : prefNat m (i + 1) = 0 := by unfold prefNat; dsimp only []; split_ifs <;> omega
        rw [hcur, he, hnxt]; omega

def waleckiZMod (p m i : ℕ) : ZMod p :=
  ((elemNat m i : ℕ) : ZMod p)

def prefZMod (p m n : ℕ) : ZMod p :=
  ((prefNat m n : ℕ) : ZMod p)

lemma natCast_ne_zero_of_lt {p k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) :
    ((k : ℕ) : ZMod p) ≠ 0 := by
  let _ : NeZero p := ⟨by omega⟩
  intro h0
  have hv := congrArg ZMod.val h0
  have hval : k = 0 := by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hkp] using hv
  omega

lemma waleckiZMod_ne_zero {p m i : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) (hi : i < 2 * m) :
    waleckiZMod p m i ≠ 0 := by
  obtain ⟨h1, h2⟩ := elemNat_bounds hm hi
  exact natCast_ne_zero_of_lt h1 (by omega)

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

lemma prefZMod_inj {p m n₁ n₂ : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m)
    (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m)
    (heq : prefZMod p m n₁ = prefZMod p m n₂) : n₁ = n₂ := by
  let _ : NeZero p := ⟨by omega⟩
  have hlt1 : prefNat m n₁ < p := by have := prefNat_lt hm h1a h1b; omega
  have hlt2 : prefNat m n₂ < p := by have := prefNat_lt hm h2a h2b; omega
  have hv := congrArg ZMod.val heq
  have hnat : prefNat m n₁ = prefNat m n₂ := by
    simpa [prefZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hv
  exact prefNat_inj hm h1a h1b h2a h2b hnat

lemma prefZMod_zero (p m : ℕ) : prefZMod p m 0 = 0 := by
  have h0 : prefNat m 0 = 0 := by unfold prefNat; dsimp only []; rw [if_pos rfl]
  simp [prefZMod, h0]

lemma prefZMod_two_mul {p m : ℕ} (hm : 1 ≤ m) : prefZMod p m (2 * m) = 0 := by
  simp [prefZMod, prefNat_two_mul hm]

lemma prefNat_step_zmod {p m i : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) (hi : i < 2 * m) :
    prefZMod p m i + waleckiZMod p m i = prefZMod p m (i + 1) := by
  rcases prefNat_step_nat hm hi with hno | hwrap
  · have hc : ((prefNat m i + elemNat m i : ℕ) : ZMod p) = ((prefNat m (i + 1) : ℕ) : ZMod p) :=
      congrArg (fun k : ℕ => (k : ZMod p)) hno
    simpa [prefZMod, waleckiZMod, Nat.cast_add] using hc
  · have hwrap' : prefNat m i + elemNat m i = p + prefNat m (i + 1) := by omega
    have hc : ((prefNat m i + elemNat m i : ℕ) : ZMod p) = ((p + prefNat m (i + 1) : ℕ) : ZMod p) :=
      congrArg (fun k : ℕ => (k : ZMod p)) hwrap'
    simpa [prefZMod, waleckiZMod, Nat.cast_add] using hc

lemma waleckiZMod_odd_pair_sum {p m k : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 3) (hodd : k % 2 = 1) :
    waleckiZMod p m k + waleckiZMod p m (k + 1) = -1 := by
  have hs := elemNat_odd_pair_sum hm hk1 hk2 hodd
  have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  have hc : ((elemNat m k + elemNat m (k + 1) + 1 : ℕ) : ZMod p) = 0 := by
    rw [hs]; exact hp0
  have hc' : waleckiZMod p m k + waleckiZMod p m (k + 1) + 1 = 0 := by
    simpa [waleckiZMod, Nat.cast_add, Nat.cast_one] using hc
  linear_combination hc'

lemma waleckiZMod_even_nonseam_pair_sum {p m k : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hk1 : 2 ≤ k) (hk2 : k ≤ 2 * m - 2) (heven : k % 2 = 0) (hnseam : k ≠ 2 * (m / 2)) :
    waleckiZMod p m k + waleckiZMod p m (k + 1) = 1 := by
  have hs := elemNat_even_nonseam_pair_sum hm hk1 hk2 heven hnseam
  have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  calc
    waleckiZMod p m k + waleckiZMod p m (k + 1)
        = ((elemNat m k + elemNat m (k + 1) : ℕ) : ZMod p) := by
          simp [waleckiZMod, Nat.cast_add]
    _ = ((2 * m + 1 + 1 : ℕ) : ZMod p) := by
          have hr : elemNat m k + elemNat m (k + 1) = 2 * m + 1 + 1 := by omega
          rw [hr]
    _ = ((2 * m + 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
    _ = 1 := by rw [hp0, zero_add]

lemma waleckiZMod_seam_pair_sum {p m : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m) :
    waleckiZMod p m (2 * (m / 2)) + waleckiZMod p m (2 * (m / 2) + 1) = 2 := by
  have hs := elemNat_seam_pair_sum hm
  have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  calc
    waleckiZMod p m (2 * (m / 2)) + waleckiZMod p m (2 * (m / 2) + 1)
        = ((elemNat m (2 * (m / 2)) + elemNat m (2 * (m / 2) + 1) : ℕ) : ZMod p) := by
          simp [waleckiZMod, Nat.cast_add]
    _ = ((2 * m + 1 + 2 : ℕ) : ZMod p) := by
          have hr : elemNat m (2 * (m / 2)) + elemNat m (2 * (m / 2) + 1) = 2 * m + 1 + 2 := by omega
          rw [hr]
    _ = ((2 * m + 1 : ℕ) : ZMod p) + 2 := by push_cast; ring
    _ = 2 := by rw [hp0, zero_add]

lemma prefNat_at_two_a {m : ℕ} (hm : 5 ≤ m) :
    prefNat m (2 * (m / 2)) = m + m / 2 := by
  have hd : (2 * (m / 2) - 2) / 2 = m / 2 - 1 := by omega
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), hd]; omega

lemma prefNat_at_two_a_sub_two {m : ℕ} (hm : 5 ≤ m) :
    prefNat m (2 * (m / 2) - 2) = m + m / 2 - 1 := by
  by_cases ha2 : m / 2 = 2
  · have h2 : 2 * (m / 2) - 2 = 2 := by omega
    rw [h2]; unfold prefNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
  · have hd : (2 * (m / 2) - 2 - 2) / 2 = m / 2 - 2 := by omega
    unfold prefNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), hd]; omega

lemma prefNat_at_two_a_add_two {m : ℕ} (hm : 5 ≤ m) :
    prefNat m (2 * (m / 2) + 2) = m + m / 2 + 2 := by
  have hsub : (2 * (m / 2) + 2) - (2 * (m / 2) + 2) = 0 := by omega
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub, if_pos rfl]
  omega

lemma prefNat_ne_mid_gap {m x : ℕ} (hm : 5 ≤ m) (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) :
    prefNat m x ≠ m + m / 2 + 1 := by
  by_cases hx_one : x = 1
  · subst hx_one; unfold prefNat; dsimp only []; rw [if_neg (by omega), if_pos rfl]; omega
  · by_cases hx_lo : x ≤ 2 * (m / 2) + 1
    · have hd_le : (x - 2) / 2 ≤ m / 2 - 1 := by omega
      unfold prefNat; dsimp only []
      rw [if_neg (by omega), if_neg hx_one, if_pos hx_lo]
      split_ifs <;> omega
    · by_cases hx_hi : x ≤ 2 * m - 1
      · unfold prefNat; dsimp only []
        rw [if_neg (by omega), if_neg hx_one, if_neg hx_lo, if_pos hx_hi]
        split_ifs <;> omega
      · have hx_end : x = 2 * m := by omega
        subst hx_end; rw [prefNat_two_mul (by omega)]; omega

lemma prefNat_one_val {m : ℕ} : prefNat m 1 = m := by
  unfold prefNat; dsimp only []; rw [if_neg (by omega), if_pos rfl]

lemma prefNat_two_val {m : ℕ} (hm : 5 ≤ m) : prefNat m 2 = m + 1 := by
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl]

lemma prefNat_three_val {m : ℕ} (hm : 5 ≤ m) : prefNat m 3 = m - 1 := by
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega

lemma prefNat_four_val {m : ℕ} (hm : 5 ≤ m) : prefNat m 4 = m + 2 := by
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]

lemma prefNat_sub1_val {m : ℕ} (hm : 5 ≤ m) : prefNat m (2 * m - 1) = 1 := by
  have hd : (2 * m - 1 - (2 * (m / 2) + 2)) / 2 = m - 2 - m / 2 := by omega
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), hd]
  omega

lemma prefNat_sub2_val {m : ℕ} (hm : 5 ≤ m) : prefNat m (2 * m - 2) = 2 * m := by
  have hd : (2 * m - 2 - (2 * (m / 2) + 2)) / 2 = m - 2 - m / 2 := by omega
  unfold prefNat; dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega), hd]
  omega

lemma prefNat_sub3_val {m : ℕ} (hm : 5 ≤ m) : prefNat m (2 * m - 3) = 2 := by
  by_cases hm5 : m = 5
  · subst hm5; unfold prefNat; decide
  · have hd : (2 * m - 3 - (2 * (m / 2) + 2)) / 2 = m - 3 - m / 2 := by omega
    unfold prefNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), hd]
    omega

lemma prefNat_odd_step_back {m w : ℕ} (hm : 5 ≤ m)
    (hw1 : 3 ≤ w) (hw2 : w ≤ 2 * m - 1) (hodd : w % 2 = 1) :
    prefNat m (w - 2) = prefNat m w + 1 := by
  by_cases hw3 : w = 3
  · subst hw3; rw [prefNat_one_val, prefNat_three_val hm]; omega
  · by_cases hlo : w ≤ 2 * (m / 2) + 1
    · have hd : (w - 2 - 2) / 2 + 1 = (w - 2) / 2 := by omega
      have h1 : prefNat m (w - 2) = m - 1 - (w - 2 - 2) / 2 := by
        unfold prefNat; dsimp only []
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      have h2 : prefNat m w = m - 1 - (w - 2) / 2 := by
        unfold prefNat; dsimp only []
        rw [if_neg (by omega), if_neg (by omega), if_pos hlo, if_neg (by omega)]
      rw [h1, h2]; omega
    · by_cases hseam : w = 2 * (m / 2) + 3
      · have hw_sub : w - 2 = 2 * (m / 2) + 1 := by omega
        have hd1 : (2 * (m / 2) + 1 - 2) / 2 = m / 2 - 1 := by omega
        have h1 : prefNat m (w - 2) = m - m / 2 := by
          rw [hw_sub]; unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), hd1]; omega
        have hd2 : (w - (2 * (m / 2) + 2)) / 2 = 0 := by omega
        have h2 : prefNat m w = m - 1 - m / 2 := by
          unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_neg hlo, if_pos hw2, if_neg (by omega), hd2]; omega
        rw [h1, h2]; omega
      · have hd : (w - 2 - (2 * (m / 2) + 2)) / 2 + 1 = (w - (2 * (m / 2) + 2)) / 2 := by omega
        have h1 : prefNat m (w - 2) = m - 1 - m / 2 - (w - 2 - (2 * (m / 2) + 2)) / 2 := by
          unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
        have h2 : prefNat m w = m - 1 - m / 2 - (w - (2 * (m / 2) + 2)) / 2 := by
          unfold prefNat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_neg hlo, if_pos hw2, if_neg (by omega)]
        rw [h1, h2]; omega

lemma prefNat_even_step_fwd {m w : ℕ} (hm : 5 ≤ m)
    (hw1 : 2 ≤ w) (hw2 : w ≤ 2 * m - 4) (heven : w % 2 = 0) (hne2a : w ≠ 2 * (m / 2)) :
    prefNat m (w + 2) = prefNat m w + 1 := by
  by_cases hlo : w < 2 * (m / 2)
  · have hd : (w + 2 - 2) / 2 = (w - 2) / 2 + 1 := by omega
    have h1 : prefNat m (w + 2) = m + 1 + (w + 2 - 2) / 2 := by
      unfold prefNat; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    have h2 : prefNat m w = m + 1 + (w - 2) / 2 := by
      unfold prefNat; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    rw [h1, h2]; omega
  · have hhi : 2 * (m / 2) + 2 ≤ w := by omega
    have hd : (w + 2 - (2 * (m / 2) + 2)) / 2 = (w - (2 * (m / 2) + 2)) / 2 + 1 := by omega
    have h1 : prefNat m (w + 2) = 2 * m + 1 - (m - 1 - m / 2) + (w + 2 - (2 * (m / 2) + 2)) / 2 := by
      unfold prefNat; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    have h2 : prefNat m w = 2 * m + 1 - (m - 1 - m / 2) + (w - (2 * (m / 2) + 2)) / 2 := by
      unfold prefNat; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    rw [h1, h2]; omega

lemma prefNat_eq_add_one_nat_imp {m x w : ℕ} (hm : 5 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (hnat : prefNat m x = prefNat m w + 1) :
    (w = 1 ∧ x = 2) ∨ (w = 2 * m ∧ x = 2 * m - 1) ∨
      (3 ≤ w ∧ w % 2 = 1 ∧ x + 2 = w) ∨
      (2 ≤ w ∧ w ≤ 2 * m - 2 ∧ w % 2 = 0 ∧ w ≠ 2 * (m / 2) ∧ x = w + 2) := by
  by_cases hw_one : w = 1
  · left; refine ⟨hw_one, ?_⟩
    rw [hw_one, prefNat_one_val, ← prefNat_two_val hm] at hnat
    exact prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
  · by_cases hw_end : w = 2 * m
    · right; left; refine ⟨hw_end, ?_⟩
      rw [hw_end, prefNat_two_mul (by omega), zero_add, ← prefNat_sub1_val hm] at hnat
      exact prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
    · by_cases hodd : w % 2 = 1
      · right; right; left
        have hw3 : 3 ≤ w := by omega
        have hstep := prefNat_odd_step_back hm hw3 (by omega) hodd
        rw [← hstep] at hnat
        have hx_eq := prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
        exact ⟨hw3, hodd, by omega⟩
      · by_cases hw_sub2 : w = 2 * m - 2
        · exfalso
          rw [hw_sub2, prefNat_sub2_val hm] at hnat
          have hlt := prefNat_lt (by omega) hx1 hx2
          omega
        · right; right; right
          have hne2a : w ≠ 2 * (m / 2) := by
            intro h2a; rw [h2a, prefNat_at_two_a hm] at hnat
            exact prefNat_ne_mid_gap hm hx1 hx2 hnat
          have hstep := prefNat_even_step_fwd hm (by omega) (by omega) (by omega) hne2a
          rw [← hstep] at hnat
          have hx_eq := prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
          exact ⟨by omega, by omega, by omega, hne2a, hx_eq⟩

lemma prefZMod_eq_add_one_imp {p m x w : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (heq : prefZMod p m x = prefZMod p m w + 1) :
    (w = 1 ∧ x = 2) ∨ (w = 2 * m ∧ x = 2 * m - 1) ∨
      (3 ≤ w ∧ w % 2 = 1 ∧ x + 2 = w) ∨
      (2 ≤ w ∧ w ≤ 2 * m - 2 ∧ w % 2 = 0 ∧ w ≠ 2 * (m / 2) ∧ x = w + 2) := by
  let _ : NeZero p := ⟨by omega⟩
  have hltx : prefNat m x < p := by have := prefNat_lt (by omega) hx1 hx2; omega
  have hltw : prefNat m w < p := by have := prefNat_lt (by omega) hw1 hw2; omega
  by_cases hw_top : prefNat m w = 2 * m
  · have hw_idx : w = 2 * m - 2 := prefNat_eq_two_mul_imp hm hw1 hw2 hw_top
    have hzero_rhs : prefZMod p m w + 1 = 0 := by
      have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
      simpa [prefZMod, hw_top, Nat.cast_add, Nat.cast_one] using hc
    rw [hzero_rhs] at heq
    have hx_eq : prefZMod p m x = prefZMod p m (2 * m) := by
      rw [heq, prefZMod_two_mul (by omega)]
    have hx_idx : x = 2 * m := prefZMod_inj hp_eq (by omega) hx1 hx2 (by omega) (by omega) hx_eq
    right; right; right
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hw_lt2 : prefNat m w + 1 < p := by omega
    have heq' : ((prefNat m x : ℕ) : ZMod p) = ((prefNat m w + 1 : ℕ) : ZMod p) := by
      simpa [prefZMod, Nat.cast_add, Nat.cast_one] using heq
    have hv : (prefNat m x) % p = (prefNat m w + 1) % p := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val heq'
    have hnat : prefNat m x = prefNat m w + 1 := by
      simpa only [Nat.mod_eq_of_lt hltx, Nat.mod_eq_of_lt hw_lt2] using hv
    exact prefNat_eq_add_one_nat_imp hm hx1 hx2 hw1 hw2 hnat

lemma prefNat_eq_add_two_nat_imp {m x w : ℕ} (hm : 5 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (hnat : prefNat m x = prefNat m w + 2) :
    (w = 1 ∧ x = 4) ∨ (w = 3 ∧ x = 2) ∨ (5 ≤ w ∧ w % 2 = 1 ∧ x + 4 = w) ∨
      (w = 2 * m ∧ x = 2 * m - 3) ∨ (w = 2 * m - 2 ∧ x = 2 * m - 1) ∨
      (w = 2 * (m / 2) ∧ x = 2 * (m / 2) + 2) ∨
      (2 ≤ w ∧ w ≤ 2 * m - 4 ∧ w % 2 = 0 ∧ w ≠ 2 * (m / 2) ∧ w + 2 ≠ 2 * (m / 2) ∧ x = w + 4) := by
  by_cases hw1_eq : w = 1
  · left; refine ⟨hw1_eq, ?_⟩
    rw [hw1_eq, prefNat_one_val, ← prefNat_four_val hm] at hnat
    exact prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
  · by_cases hw3_eq : w = 3
    · right; left; refine ⟨hw3_eq, ?_⟩
      have hr : m - 1 + 2 = m + 1 := by omega
      rw [hw3_eq, prefNat_three_val hm, hr, ← prefNat_two_val hm] at hnat
      exact prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
    · by_cases hodd : w % 2 = 1
      · right; right; left
        have hw5 : 5 ≤ w := by omega
        have hs1 := prefNat_odd_step_back hm (by omega) (by omega) hodd
        have hs2 := prefNat_odd_step_back hm (w := w - 2) (by omega) (by omega) (by omega)
        have hsub : w - 2 - 2 = w - 4 := by omega
        rw [hsub] at hs2
        have htwo : prefNat m (w - 4) = prefNat m w + 2 := by omega
        rw [← htwo] at hnat
        have hx_eq := prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
        exact ⟨hw5, hodd, by omega⟩
      · by_cases hw_end : w = 2 * m
        · right; right; right; left; refine ⟨hw_end, ?_⟩
          rw [hw_end, prefNat_two_mul (by omega), zero_add, ← prefNat_sub3_val hm] at hnat
          exact prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
        · by_cases hw_sub2 : w = 2 * m - 2
          · exfalso
            rw [hw_sub2, prefNat_sub2_val hm] at hnat
            have hlt := prefNat_lt (by omega) hx1 hx2
            omega
          · by_cases hw_2a : w = 2 * (m / 2)
            · right; right; right; right; right; left
              refine ⟨hw_2a, ?_⟩
              rw [hw_2a, prefNat_at_two_a hm, ← prefNat_at_two_a_add_two hm] at hnat
              exact prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
            · by_cases hw_sub4 : w = 2 * m - 4
              · exfalso
                have hw_val := prefNat_even_step_fwd hm (w := 2 * m - 4) (by omega) (by omega) (by omega) (by omega)
                have hadd : 2 * m - 4 + 2 = 2 * m - 2 := by omega
                rw [hadd, prefNat_sub2_val hm] at hw_val
                rw [hw_sub4] at hnat
                have hlt := prefNat_lt (by omega) hx1 hx2
                omega
              · right; right; right; right; right; right
                have hne_pre : w + 2 ≠ 2 * (m / 2) := by
                  intro hpre
                  have hw_eq : w = 2 * (m / 2) - 2 := by omega
                  rw [hw_eq, prefNat_at_two_a_sub_two hm] at hnat
                  have hgap : m + m / 2 - 1 + 2 = m + m / 2 + 1 := by omega
                  rw [hgap] at hnat
                  exact prefNat_ne_mid_gap hm hx1 hx2 hnat
                have hs1 := prefNat_even_step_fwd hm (by omega) (by omega) (by omega) hw_2a
                have hs2 := prefNat_even_step_fwd hm (w := w + 2) (by omega) (by omega) (by omega) hne_pre
                have hadd4 : w + 2 + 2 = w + 4 := by omega
                rw [hadd4] at hs2
                have htwo : prefNat m (w + 4) = prefNat m w + 2 := by omega
                rw [← htwo] at hnat
                have hx_eq := prefNat_inj (by omega) hx1 hx2 (by omega) (by omega) hnat
                exact ⟨by omega, by omega, by omega, hw_2a, hne_pre, hx_eq⟩

lemma prefZMod_eq_add_two_imp {p m x w : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (heq : prefZMod p m x = prefZMod p m w + 2) :
    (w = 1 ∧ x = 4) ∨ (w = 3 ∧ x = 2) ∨ (5 ≤ w ∧ w % 2 = 1 ∧ x + 4 = w) ∨
      (w = 2 * m ∧ x = 2 * m - 3) ∨ (w = 2 * m - 2 ∧ x = 2 * m - 1) ∨
      (w = 2 * (m / 2) ∧ x = 2 * (m / 2) + 2) ∨
      (2 ≤ w ∧ w ≤ 2 * m - 4 ∧ w % 2 = 0 ∧ w ≠ 2 * (m / 2) ∧ w + 2 ≠ 2 * (m / 2) ∧ x = w + 4) := by
  let _ : NeZero p := ⟨by omega⟩
  have hltx : prefNat m x < p := by have := prefNat_lt (by omega) hx1 hx2; omega
  have hltw : prefNat m w < p := by have := prefNat_lt (by omega) hw1 hw2; omega
  by_cases hw_top : prefNat m w = 2 * m
  · have hw_idx : w = 2 * m - 2 := prefNat_eq_two_mul_imp hm hw1 hw2 hw_top
    have hone_rhs : prefZMod p m w + 2 = 1 := by
      have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
      calc
        prefZMod p m w + 2 = ((2 * m + 1 : ℕ) : ZMod p) + 1 := by
          simp [prefZMod, hw_top]; ring
        _ = 1 := by rw [hc, zero_add]
    rw [hone_rhs] at heq
    have heq1 : ((prefNat m x : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa [prefZMod] using heq
    have hv1 : (prefNat m x) % p = 1 % p := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val heq1
    have h1lt : 1 < p := by omega
    have hnat1 : prefNat m x = 1 := by
      simpa only [Nat.mod_eq_of_lt hltx, Nat.mod_eq_of_lt h1lt] using hv1
    have hx_idx : x = 2 * m - 1 := prefNat_eq_one_imp hm hx1 hx2 hnat1
    right; right; right; right; left
    exact ⟨hw_idx, hx_idx⟩
  · by_cases hw_sub1 : prefNat m w = 2 * m - 1
    · have hw_idx : w = 2 * m - 4 := prefNat_eq_two_mul_sub_one_imp hm hw1 hw2 hw_sub1
      have hzero_rhs : prefZMod p m w + 2 = 0 := by
        have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
        have hsum_eq : (2 * m - 1) + 2 = 2 * m + 1 := by omega
        calc
          prefZMod p m w + 2 = (((2 * m - 1) + 2 : ℕ) : ZMod p) := by
            simp [prefZMod, hw_sub1]
          _ = ((2 * m + 1 : ℕ) : ZMod p) := by rw [hsum_eq]
          _ = 0 := hc
      rw [hzero_rhs] at heq
      have hx_eq : prefZMod p m x = prefZMod p m (2 * m) := by
        rw [heq, prefZMod_two_mul (by omega)]
      have hx_idx : x = 2 * m := prefZMod_inj hp_eq (by omega) hx1 hx2 (by omega) (by omega) hx_eq
      by_cases h2a_eq : w = 2 * (m / 2)
      · omega
      · by_cases hpre_eq : w + 2 = 2 * (m / 2)
        · omega
        · right; right; right; right; right; right
          exact ⟨by omega, by omega, by omega, h2a_eq, hpre_eq, by omega⟩
    · have hw_lt3 : prefNat m w + 2 < p := by omega
      have heq' : ((prefNat m x : ℕ) : ZMod p) = ((prefNat m w + 2 : ℕ) : ZMod p) := by
        simpa [prefZMod, Nat.cast_add, Nat.cast_ofNat] using heq
      have hv : (prefNat m x) % p = (prefNat m w + 2) % p := by
        simpa only [ZMod.val_natCast] using congrArg ZMod.val heq'
      have hnat : prefNat m x = prefNat m w + 2 := by
        simpa only [Nat.mod_eq_of_lt hltx, Nat.mod_eq_of_lt hw_lt3] using hv
      exact prefNat_eq_add_two_nat_imp hm hx1 hx2 hw1 hw2 hnat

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
    subst hn0; rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [waleckiSeqAux, List.take]
      rw [ih n (i + 1) (by omega)]

lemma waleckiSeqAux_mem {α : Type*} (f : ℕ → α) (k i : ℕ) (x : α) :
    x ∈ waleckiSeqAux f k i ↔ ∃ j, j < k ∧ f (i + j) = x := by
  induction k generalizing i with
  | zero => simp [waleckiSeqAux]
  | succ k ih =>
    simp only [waleckiSeqAux, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨j + 1, by omega, by ring_nf⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => left; simp
      | succ j =>
        right; refine ⟨j, by omega, ?_⟩; congr 1; omega

lemma waleckiSeqAux_nodup {α : Type*} (f : ℕ → α) (k i : ℕ)
    (hinj : ∀ a b, a < i + k → b < i + k → f a = f b → a = b) :
    (waleckiSeqAux f k i).Nodup := by
  induction k generalizing i with
  | zero => simp [waleckiSeqAux]
  | succ k ih =>
    simp only [waleckiSeqAux, List.nodup_cons, waleckiSeqAux_mem]
    refine ⟨?_, ih (i + 1) (fun a b ha hb hab => hinj a b (by omega) (by omega) hab)⟩
    rintro ⟨j, hj, heq⟩
    have hidx := hinj (i + 1 + j) i (by omega) (by omega) heq
    omega

def waleckiList (p m : ℕ) : List (ZMod p) :=
  waleckiSeqAux (waleckiZMod p m) (2 * m) 0

lemma waleckiList_nodup {p m : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) :
    (waleckiList p m).Nodup := by
  apply waleckiSeqAux_nodup
  intro a b ha hb hab
  exact waleckiZMod_inj hp_eq hm (by omega) (by omega) hab

lemma waleckiList_toFinset {p m : ℕ} [NeZero p] (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) :
    (waleckiList p m).toFinset = (Finset.univ : Finset (ZMod p)).erase 0 := by
  have hnodup := waleckiList_nodup hp_eq hm
  have hlen : (waleckiList p m).length = 2 * m :=
    waleckiSeqAux_length (waleckiZMod p m) (2 * m) 0
  let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hCardU : U.card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hSub : (waleckiList p m).toFinset ⊆ U := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨j, hj, rfl⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 x).mp hx
    simp only [zero_add] at *
    exact Finset.mem_erase.mpr ⟨waleckiZMod_ne_zero hp_eq hm hj, Finset.mem_univ _⟩
  have hCardL : (waleckiList p m).toFinset.card = 2 * m := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  exact Finset.eq_of_subset_of_card_le hSub (by rw [hCardL, ← hCardU])

lemma card_complement_five (p : ℕ) (hp : p.Prime) (w₁ w₂ w₃ w₄ : ZMod p)
    (hw1 : w₁ ≠ 0) (hw2 : w₂ ≠ 0) (hw3 : w₃ ≠ 0) (hw4 : w₄ ≠ 0)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ w₁ ∧ x ≠ w₂ ∧ x ≠ w₃ ∧ x ≠ w₄) :
    C.card = p - 5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hB5 : ({0, w₁, w₂, w₃, w₄} : Finset (ZMod p)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hw1.symm, hw2.symm, hw3.symm, hw4.symm]),
        Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_insert_of_notMem (by simp [h34]),
        Finset.card_singleton]
  have hEq : C = Finset.univ \ ({0, w₁, w₂, w₃, w₄} : Finset (ZMod p)) := by
    ext x
    simp only [hC, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hB5]

def cycRaw (m c_cut u : ℕ) : ℕ :=
  if c_cut + 1 + u < 2 * m then c_cut + 1 + u else c_cut + 1 + u - 2 * m

def cycEndIdx (m c_cut u : ℕ) : ℕ :=
  if c_cut + 1 + u ≤ 2 * m then c_cut + 1 + u else c_cut + 1 + u - 2 * m

lemma cycRaw_lt {m c_cut u : ℕ} (hc : c_cut < 2 * m) (hu : u < 2 * m - 1) :
    cycRaw m c_cut u < 2 * m := by
  unfold cycRaw; split_ifs <;> omega

lemma cycRaw_inj {m c_cut u₁ u₂ : ℕ} (hc : c_cut < 2 * m)
    (h1 : u₁ < 2 * m - 1) (h2 : u₂ < 2 * m - 1)
    (heq : cycRaw m c_cut u₁ = cycRaw m c_cut u₂) : u₁ = u₂ := by
  unfold cycRaw at heq; split_ifs at heq <;> omega

lemma cycRaw_ne_cut {m c_cut u : ℕ} (hc : c_cut < 2 * m) (hu : u < 2 * m - 1) :
    cycRaw m c_cut u ≠ c_cut := by
  unfold cycRaw; split_ifs <;> omega

lemma cycEndIdx_bounds {m c_cut u : ℕ} (hm : 1 ≤ m) (hc : c_cut < 2 * m) (hu : u ≤ 2 * m - 1) :
    1 ≤ cycEndIdx m c_cut u ∧ cycEndIdx m c_cut u ≤ 2 * m := by
  unfold cycEndIdx; split_ifs <;> omega

lemma cycEndIdx_zero {m c_cut : ℕ} (hc : c_cut < 2 * m) :
    cycEndIdx m c_cut 0 = c_cut + 1 := by
  unfold cycEndIdx; rw [if_pos (by omega)]

lemma cycEndIdx_inj {m c_cut u₁ u₂ : ℕ} (hc : c_cut < 2 * m)
    (h1 : u₁ ≤ 2 * m - 1) (h2 : u₂ ≤ 2 * m - 1)
    (heq : cycEndIdx m c_cut u₁ = cycEndIdx m c_cut u₂) : u₁ = u₂ := by
  unfold cycEndIdx at heq; split_ifs at heq <;> omega

lemma cycEndIdx_step_zmod {p m c_cut u : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m)
    (hc : c_cut < 2 * m) (hu : u < 2 * m - 1) :
    prefZMod p m (cycEndIdx m c_cut u) + waleckiZMod p m (cycRaw m c_cut u) =
      prefZMod p m (cycEndIdx m c_cut (u + 1)) := by
  by_cases hlt : c_cut + 1 + u < 2 * m
  · have he0 : cycEndIdx m c_cut u = c_cut + 1 + u := by unfold cycEndIdx; rw [if_pos (by omega)]
    have hr0 : cycRaw m c_cut u = c_cut + 1 + u := by unfold cycRaw; rw [if_pos hlt]
    have he1 : cycEndIdx m c_cut (u + 1) = (c_cut + 1 + u) + 1 := by
      unfold cycEndIdx; rw [if_pos (by omega)]; omega
    rw [he0, hr0, he1]
    exact prefNat_step_zmod hp_eq hm hlt
  · by_cases heq2m : c_cut + 1 + u = 2 * m
    · have he0 : cycEndIdx m c_cut u = 2 * m := by unfold cycEndIdx; rw [if_pos (by omega)]; omega
      have hr0 : cycRaw m c_cut u = 0 := by unfold cycRaw; rw [if_neg (by omega)]; omega
      have he1 : cycEndIdx m c_cut (u + 1) = 1 := by unfold cycEndIdx; rw [if_neg (by omega)]; omega
      rw [he0, hr0, he1, prefZMod_two_mul hm, ← prefZMod_zero p m]
      exact prefNat_step_zmod hp_eq hm (by omega)
    · have hgt : 2 * m < c_cut + 1 + u := by omega
      have he0 : cycEndIdx m c_cut u = c_cut + 1 + u - 2 * m := by
        unfold cycEndIdx; rw [if_neg (by omega)]
      have hr0 : cycRaw m c_cut u = c_cut + 1 + u - 2 * m := by
        unfold cycRaw; rw [if_neg (by omega)]
      have he1 : cycEndIdx m c_cut (u + 1) = (c_cut + 1 + u - 2 * m) + 1 := by
        unfold cycEndIdx; rw [if_neg (by omega)]; omega
      rw [he0, hr0, he1]
      exact prefNat_step_zmod hp_eq hm (by omega)

def dualAdjIdx (u₁ u₂ j : ℕ) : ℕ :=
  if j < u₁ then j
  else if j < u₂ - 2 then j + 2
  else j + 4

def k5bIdx (m c_cut e_idx u₁ u₂ k : ℕ) : ℕ :=
  if k = 0 then e_idx else cycRaw m c_cut (dualAdjIdx u₁ u₂ (k - 1))

def k5bCorePref (p m c_cut u₁ u₂ : ℕ) (δ₁ δ₂ : ZMod p) (j : ℕ) : ZMod p :=
  if j ≤ u₁ then prefZMod p m (cycEndIdx m c_cut j)
  else if j ≤ u₂ - 2 then prefZMod p m (cycEndIdx m c_cut (j + 2)) + δ₁
  else prefZMod p m (cycEndIdx m c_cut (j + 4)) + δ₁ + δ₂

def k5bFullPref (p m c_cut e_idx u₁ u₂ : ℕ) (δ₁ δ₂ : ZMod p) (n : ℕ) : ZMod p :=
  if n = 0 then 0
  else (waleckiZMod p m e_idx - prefZMod p m (c_cut + 1)) +
    k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (n - 1)

lemma dualAdjIdx_lt {m u₁ u₂ j : ℕ} (hm : 5 ≤ m)
    (hgap : u₁ + 2 ≤ u₂) (hu2 : u₂ ≤ 2 * m - 3) (hj : j < 2 * m - 5) :
    dualAdjIdx u₁ u₂ j < 2 * m - 1 := by
  unfold dualAdjIdx; split_ifs <;> omega

lemma dualAdjIdx_inj {u₁ u₂ j₁ j₂ : ℕ} (hgap : u₁ + 2 ≤ u₂)
    (heq : dualAdjIdx u₁ u₂ j₁ = dualAdjIdx u₁ u₂ j₂) : j₁ = j₂ := by
  unfold dualAdjIdx at heq; split_ifs at heq <;> omega

lemma dualAdjIdx_avoids {u₁ u₂ j : ℕ} (hgap : u₁ + 2 ≤ u₂) :
    dualAdjIdx u₁ u₂ j ≠ u₁ ∧ dualAdjIdx u₁ u₂ j ≠ u₁ + 1 ∧
      dualAdjIdx u₁ u₂ j ≠ u₂ ∧ dualAdjIdx u₁ u₂ j ≠ u₂ + 1 := by
  unfold dualAdjIdx; split_ifs <;> omega

lemma k5bFullPref_step {p m c_cut e_idx u₁ u₂ : ℕ} {δ₁ δ₂ : ZMod p}
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hgap : u₁ + 2 ≤ u₂) (hu2 : u₂ ≤ 2 * m - 3)
    (hp1 : waleckiZMod p m (cycRaw m c_cut u₁) + waleckiZMod p m (cycRaw m c_cut (u₁ + 1)) + δ₁ = 0)
    (hp2 : waleckiZMod p m (cycRaw m c_cut u₂) + waleckiZMod p m (cycRaw m c_cut (u₂ + 1)) + δ₂ = 0)
    {k : ℕ} (hk : k < 2 * m - 4) :
    k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ k + waleckiZMod p m (k5bIdx m c_cut e_idx u₁ u₂ k) =
      k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ (k + 1) := by
  cases k with
  | zero =>
    unfold k5bFullPref k5bIdx k5bCorePref
    rw [if_pos rfl, if_pos rfl, if_neg (Nat.succ_ne_zero 0)]
    simp only [Nat.add_sub_cancel, if_pos (Nat.zero_le u₁), cycEndIdx_zero hc]
    ring
  | succ j =>
    have hj_lt : j < 2 * m - 5 := by omega
    have hfk : k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ (j + 1) =
        (waleckiZMod p m e_idx - prefZMod p m (c_cut + 1)) + k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ j := by
      unfold k5bFullPref; rw [if_neg (Nat.succ_ne_zero j)]; simp
    have hfk1 : k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ (j + 1 + 1) =
        (waleckiZMod p m e_idx - prefZMod p m (c_cut + 1)) +
          k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (j + 1) := by
      unfold k5bFullPref; rw [if_neg (Nat.succ_ne_zero (j + 1))]; simp
    have hidx : k5bIdx m c_cut e_idx u₁ u₂ (j + 1) = cycRaw m c_cut (dualAdjIdx u₁ u₂ j) := by
      unfold k5bIdx; rw [if_neg (Nat.succ_ne_zero j)]; simp
    rw [hfk, hfk1, hidx, add_assoc]
    congr 1
    by_cases h1 : j < u₁
    · have hc0 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ j = prefZMod p m (cycEndIdx m c_cut j) := by
        unfold k5bCorePref; rw [if_pos (by omega)]
      have hc1 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (j + 1) =
          prefZMod p m (cycEndIdx m c_cut (j + 1)) := by
        unfold k5bCorePref; rw [if_pos (by omega)]
      have hd0 : dualAdjIdx u₁ u₂ j = j := by unfold dualAdjIdx; rw [if_pos h1]
      rw [hc0, hc1, hd0]
      exact cycEndIdx_step_zmod hp_eq (by omega) hc (by omega)
    · by_cases hjeq1 : j = u₁
      · subst hjeq1
        have hc0 : k5bCorePref p m c_cut j u₂ δ₁ δ₂ j = prefZMod p m (cycEndIdx m c_cut j) := by
          unfold k5bCorePref; rw [if_pos (le_refl j)]
        have hs0 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := j) (by omega)
        have hs1 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := j + 1) (by omega)
        have hs2 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := j + 2) (by omega)
        by_cases hback : j < u₂ - 2
        · have hc1 : k5bCorePref p m c_cut j u₂ δ₁ δ₂ (j + 1) =
              prefZMod p m (cycEndIdx m c_cut (j + 3)) + δ₁ := by
            unfold k5bCorePref; rw [if_neg (by omega), if_pos (by omega)]
          have hd0 : dualAdjIdx j u₂ j = j + 2 := by
            unfold dualAdjIdx; rw [if_neg (by omega), if_pos hback]
          rw [hc0, hc1, hd0]
          linear_combination hs0 + hs1 + hs2 - hp1
        · have hu2_eq : u₂ = j + 2 := by omega
          subst hu2_eq
          have hs3 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := j + 3) (by omega)
          have hs4 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := j + 4) (by omega)
          have hc1 : k5bCorePref p m c_cut j (j + 2) δ₁ δ₂ (j + 1) =
              prefZMod p m (cycEndIdx m c_cut (j + 5)) + δ₁ + δ₂ := by
            unfold k5bCorePref; rw [if_neg (by omega), if_neg (by omega)]
          have hd0 : dualAdjIdx j (j + 2) j = j + 4 := by
            unfold dualAdjIdx; rw [if_neg (by omega), if_neg (by omega)]
          rw [hc0, hc1, hd0]
          linear_combination hs0 + hs1 + hs2 + hs3 + hs4 - hp1 - hp2
      · by_cases h2 : j + 1 ≤ u₂ - 2
        · have hc0 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ j =
              prefZMod p m (cycEndIdx m c_cut (j + 2)) + δ₁ := by
            unfold k5bCorePref; rw [if_neg (by omega), if_pos (by omega)]
          have hc1 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (j + 1) =
              prefZMod p m (cycEndIdx m c_cut (j + 3)) + δ₁ := by
            unfold k5bCorePref; rw [if_neg (by omega), if_pos h2]
          have hd0 : dualAdjIdx u₁ u₂ j = j + 2 := by
            unfold dualAdjIdx; rw [if_neg (by omega), if_pos (by omega)]
          have hs := cycEndIdx_step_zmod hp_eq (by omega) hc (u := j + 2) (by omega)
          rw [hc0, hc1, hd0]
          linear_combination hs
        · by_cases hjeq2 : j = u₂ - 2
          · have hu2_ge : u₁ + 3 ≤ u₂ := by omega
            have hc0 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ j =
                prefZMod p m (cycEndIdx m c_cut (j + 2)) + δ₁ := by
              unfold k5bCorePref; rw [if_neg (by omega), if_pos (by omega)]
            have hc1 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (j + 1) =
                prefZMod p m (cycEndIdx m c_cut (j + 5)) + δ₁ + δ₂ := by
              unfold k5bCorePref; rw [if_neg (by omega), if_neg (by omega)]
            have hd0 : dualAdjIdx u₁ u₂ j = j + 4 := by
              unfold dualAdjIdx; rw [if_neg (by omega), if_neg (by omega)]
            have hj2 : j + 2 = u₂ := by omega
            have hj3 : j + 3 = u₂ + 1 := by omega
            have hj4 : j + 4 = u₂ + 2 := by omega
            have hj5 : j + 5 = u₂ + 3 := by omega
            have hs0 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := u₂) (by omega)
            have hs1 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := u₂ + 1) (by omega)
            have hs2 := cycEndIdx_step_zmod hp_eq (by omega) hc (u := u₂ + 2) (by omega)
            rw [hc0, hc1, hd0, hj2, hj4, hj5]
            linear_combination hs0 + hs1 + hs2 - hp2
          · have hc0 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ j =
                prefZMod p m (cycEndIdx m c_cut (j + 4)) + δ₁ + δ₂ := by
              unfold k5bCorePref; rw [if_neg (by omega), if_neg (by omega)]
            have hc1 : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (j + 1) =
                prefZMod p m (cycEndIdx m c_cut (j + 5)) + δ₁ + δ₂ := by
              unfold k5bCorePref; rw [if_neg (by omega), if_neg (by omega)]
            have hd0 : dualAdjIdx u₁ u₂ j = j + 4 := by
              unfold dualAdjIdx; rw [if_neg (by omega), if_neg (by omega)]
            have hs := cycEndIdx_step_zmod hp_eq (by omega) hc (u := j + 4) (by omega)
            rw [hc0, hc1, hd0]
            linear_combination hs

lemma k5bSeqAux_sum {p m c_cut e_idx u₁ u₂ : ℕ} {δ₁ δ₂ : ZMod p}
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hgap : u₁ + 2 ≤ u₂) (hu2 : u₂ ≤ 2 * m - 3)
    (hp1 : waleckiZMod p m (cycRaw m c_cut u₁) + waleckiZMod p m (cycRaw m c_cut (u₁ + 1)) + δ₁ = 0)
    (hp2 : waleckiZMod p m (cycRaw m c_cut u₂) + waleckiZMod p m (cycRaw m c_cut (u₂ + 1)) + δ₂ = 0)
    (n k : ℕ) (hbound : k + n ≤ 2 * m - 4) :
    k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ k +
      (waleckiSeqAux (fun i => waleckiZMod p m (k5bIdx m c_cut e_idx u₁ u₂ i)) n k).sum =
      k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ (k + n) := by
  induction n generalizing k with
  | zero => simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    rw [← add_assoc, k5bFullPref_step hp_eq hm hc hgap hu2 hp1 hp2 (by omega), ih (k + 1) (by omega)]
    congr 1; omega

def Step1Rel (m x w : ℕ) : Prop :=
  (w = 1 ∧ x = 2) ∨ (w = 2 * m ∧ x = 2 * m - 1) ∨
    (3 ≤ w ∧ w % 2 = 1 ∧ x + 2 = w) ∨
    (2 ≤ w ∧ w ≤ 2 * m - 2 ∧ w % 2 = 0 ∧ w ≠ 2 * (m / 2) ∧ x = w + 2)

def Step2Rel (m x w : ℕ) : Prop :=
  (w = 1 ∧ x = 4) ∨ (w = 3 ∧ x = 2) ∨ (5 ≤ w ∧ w % 2 = 1 ∧ x + 4 = w) ∨
    (w = 2 * m ∧ x = 2 * m - 3) ∨ (w = 2 * m - 2 ∧ x = 2 * m - 1) ∨
    (w = 2 * (m / 2) ∧ x = 2 * (m / 2) + 2) ∨
    (2 ≤ w ∧ w ≤ 2 * m - 4 ∧ w % 2 = 0 ∧ w ≠ 2 * (m / 2) ∧ w + 2 ≠ 2 * (m / 2) ∧ x = w + 4)

lemma step1_of_zmod {p m c_cut u_x u_w : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (hx : u_x ≤ 2 * m - 1) (hw : u_w ≤ 2 * m - 1)
    (heq : prefZMod p m (cycEndIdx m c_cut u_x) = prefZMod p m (cycEndIdx m c_cut u_w) + 1) :
    Step1Rel m (cycEndIdx m c_cut u_x) (cycEndIdx m c_cut u_w) := by
  obtain ⟨hx1, hx2⟩ := cycEndIdx_bounds (by omega) hc hx
  obtain ⟨hw1, hw2⟩ := cycEndIdx_bounds (by omega) hc hw
  exact prefZMod_eq_add_one_imp hp_eq hm hx1 hx2 hw1 hw2 heq

lemma step2_of_zmod {p m c_cut u_x u_w : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (hx : u_x ≤ 2 * m - 1) (hw : u_w ≤ 2 * m - 1)
    (heq : prefZMod p m (cycEndIdx m c_cut u_x) = prefZMod p m (cycEndIdx m c_cut u_w) + 2) :
    Step2Rel m (cycEndIdx m c_cut u_x) (cycEndIdx m c_cut u_w) := by
  obtain ⟨hx1, hx2⟩ := cycEndIdx_bounds (by omega) hc hx
  obtain ⟨hw1, hw2⟩ := cycEndIdx_bounds (by omega) hc hw
  exact prefZMod_eq_add_two_imp hp_eq hm hx1 hx2 hw1 hw2 heq

lemma k5bIdx_lt {m c_cut e_idx u₁ u₂ k : ℕ} (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (he : e_idx < 2 * m)
    (hgap : u₁ + 2 ≤ u₂) (hu2 : u₂ ≤ 2 * m - 3) (hk : k < 2 * m - 4) :
    k5bIdx m c_cut e_idx u₁ u₂ k < 2 * m := by
  unfold k5bIdx
  split_ifs with h0
  · exact he
  · exact cycRaw_lt hc (dualAdjIdx_lt hm hgap hu2 (by omega))

lemma k5bIdx_inj {m c_cut e_idx u₁ u₂ k₁ k₂ : ℕ} (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (hgap : u₁ + 2 ≤ u₂) (hu2 : u₂ ≤ 2 * m - 3)
    (he_mem : e_idx = cycRaw m c_cut u₁ ∨ e_idx = cycRaw m c_cut (u₁ + 1) ∨
      e_idx = cycRaw m c_cut u₂ ∨ e_idx = cycRaw m c_cut (u₂ + 1))
    (hk1 : k₁ < 2 * m - 4) (hk2 : k₂ < 2 * m - 4)
    (heq : k5bIdx m c_cut e_idx u₁ u₂ k₁ = k5bIdx m c_cut e_idx u₁ u₂ k₂) :
    k₁ = k₂ := by
  unfold k5bIdx at heq
  by_cases h1 : k₁ = 0
  · by_cases h2 : k₂ = 0
    · omega
    · exfalso
      rw [if_pos h1, if_neg h2] at heq
      have hd_lt := dualAdjIdx_lt hm hgap hu2 (j := k₂ - 1) (by omega)
      obtain ⟨av1, av2, av3, av4⟩ := dualAdjIdx_avoids (j := k₂ - 1) hgap
      rcases he_mem with h | h | h | h
      · rw [h] at heq; exact av1 (cycRaw_inj hc (by omega) hd_lt heq).symm
      · rw [h] at heq; exact av2 (cycRaw_inj hc (by omega) hd_lt heq).symm
      · rw [h] at heq; exact av3 (cycRaw_inj hc (by omega) hd_lt heq).symm
      · rw [h] at heq; exact av4 (cycRaw_inj hc (by omega) hd_lt heq).symm
  · by_cases h2 : k₂ = 0
    · exfalso
      rw [if_neg h1, if_pos h2] at heq
      have hd_lt := dualAdjIdx_lt hm hgap hu2 (j := k₁ - 1) (by omega)
      obtain ⟨av1, av2, av3, av4⟩ := dualAdjIdx_avoids (j := k₁ - 1) hgap
      rcases he_mem with h | h | h | h
      · rw [h] at heq; exact av1 (cycRaw_inj hc hd_lt (by omega) heq)
      · rw [h] at heq; exact av2 (cycRaw_inj hc hd_lt (by omega) heq)
      · rw [h] at heq; exact av3 (cycRaw_inj hc hd_lt (by omega) heq)
      · rw [h] at heq; exact av4 (cycRaw_inj hc hd_lt (by omega) heq)
    · rw [if_neg h1, if_neg h2] at heq
      have hu_eq := cycRaw_inj hc
        (dualAdjIdx_lt hm hgap hu2 (by omega))
        (dualAdjIdx_lt hm hgap hu2 (by omega)) heq
      have hj_eq := dualAdjIdx_inj hgap hu_eq
      omega

lemma k5bCorePref_lt_inj {p m c_cut u₁ u₂ : ℕ} {δ₁ δ₂ : ZMod p}
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hgap : u₁ + 2 ≤ u₂) (hu2 : u₂ ≤ 2 * m - 3)
    (h12 : ∀ a b, a ≤ u₁ → u₁ + 3 ≤ b → b ≤ u₂ →
      prefZMod p m (cycEndIdx m c_cut a) ≠ prefZMod p m (cycEndIdx m c_cut b) + δ₁)
    (h23 : ∀ b c, u₁ + 3 ≤ b → b ≤ u₂ → u₂ + 3 ≤ c → c ≤ 2 * m - 1 →
      prefZMod p m (cycEndIdx m c_cut b) + δ₁ ≠ prefZMod p m (cycEndIdx m c_cut c) + δ₁ + δ₂)
    (h13 : ∀ a c, a ≤ u₁ → u₂ + 3 ≤ c → c ≤ 2 * m - 1 →
      prefZMod p m (cycEndIdx m c_cut a) ≠ prefZMod p m (cycEndIdx m c_cut c) + δ₁ + δ₂)
    {j₁ j₂ : ℕ} (hlt : j₁ < j₂) (hj2 : j₂ < 2 * m - 4)
    (heq : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ j₁ = k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ j₂) :
    False := by
  unfold k5bCorePref at heq
  by_cases z1a : j₁ ≤ u₁
  · rw [if_pos z1a] at heq
    by_cases z2a : j₂ ≤ u₁
    · rw [if_pos z2a] at heq
      obtain ⟨b1a, b1b⟩ := cycEndIdx_bounds (by omega) hc (u := j₁) (by omega)
      obtain ⟨b2a, b2b⟩ := cycEndIdx_bounds (by omega) hc (u := j₂) (by omega)
      have hz := prefZMod_inj hp_eq (by omega) b1a b1b b2a b2b heq
      have hu := cycEndIdx_inj hc (by omega) (by omega) hz
      omega
    · rw [if_neg z2a] at heq
      by_cases z2b : j₂ ≤ u₂ - 2
      · rw [if_pos z2b] at heq
        exact h12 j₁ (j₂ + 2) z1a (by omega) (by omega) heq
      · rw [if_neg z2b] at heq
        exact h13 j₁ (j₂ + 4) z1a (by omega) (by omega) heq
  · rw [if_neg z1a] at heq
    by_cases z1b : j₁ ≤ u₂ - 2
    · rw [if_pos z1b] at heq
      have z2na : ¬(j₂ ≤ u₁) := by omega
      rw [if_neg z2na] at heq
      by_cases z2b : j₂ ≤ u₂ - 2
      · rw [if_pos z2b] at heq
        have heq' : prefZMod p m (cycEndIdx m c_cut (j₁ + 2)) =
            prefZMod p m (cycEndIdx m c_cut (j₂ + 2)) := by linear_combination heq
        obtain ⟨b1a, b1b⟩ := cycEndIdx_bounds (by omega) hc (u := j₁ + 2) (by omega)
        obtain ⟨b2a, b2b⟩ := cycEndIdx_bounds (by omega) hc (u := j₂ + 2) (by omega)
        have hz := prefZMod_inj hp_eq (by omega) b1a b1b b2a b2b heq'
        have hu := cycEndIdx_inj hc (by omega) (by omega) hz
        omega
      · rw [if_neg z2b] at heq
        exact h23 (j₁ + 2) (j₂ + 4) (by omega) (by omega) (by omega) (by omega) heq
    · rw [if_neg z1b] at heq
      have z2na : ¬(j₂ ≤ u₁) := by omega
      have z2nb : ¬(j₂ ≤ u₂ - 2) := by omega
      rw [if_neg z2na, if_neg z2nb] at heq
      have heq' : prefZMod p m (cycEndIdx m c_cut (j₁ + 4)) =
          prefZMod p m (cycEndIdx m c_cut (j₂ + 4)) := by linear_combination heq
      obtain ⟨b1a, b1b⟩ := cycEndIdx_bounds (by omega) hc (u := j₁ + 4) (by omega)
      obtain ⟨b2a, b2b⟩ := cycEndIdx_bounds (by omega) hc (u := j₂ + 4) (by omega)
      have hz := prefZMod_inj hp_eq (by omega) b1a b1b b2a b2b heq'
      have hu := cycEndIdx_inj hc (by omega) (by omega) hz
      omega

lemma k5bMaster_valid {p m c_cut e_idx u₁ u₂ qv c₁ c₂ : ℕ} {δ₁ δ₂ : ZMod p}
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (he : e_idx < 2 * m)
    (hqv_lt : qv + 1 < 2 * m) (hc1_lt : c₁ < c₂) (hc2_lt : c₂ < 2 * m)
    (hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1) (hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1)
    (hgap : u₁ + 2 ≤ u₂) (hu2 : u₂ ≤ 2 * m - 3)
    (he_mem : e_idx = cycRaw m c_cut u₁ ∨ e_idx = cycRaw m c_cut (u₁ + 1) ∨
      e_idx = cycRaw m c_cut u₂ ∨ e_idx = cycRaw m c_cut (u₂ + 1))
    (he_not_forb : e_idx ≠ qv ∧ e_idx ≠ qv + 1 ∧ e_idx ≠ c₁ ∧ e_idx ≠ c₂)
    (hforb_cov : ∀ idx, idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂ →
      idx = c_cut ∨ idx = cycRaw m c_cut u₁ ∨ idx = cycRaw m c_cut (u₁ + 1) ∨
        idx = cycRaw m c_cut u₂ ∨ idx = cycRaw m c_cut (u₂ + 1))
    (hp1 : waleckiZMod p m (cycRaw m c_cut u₁) + waleckiZMod p m (cycRaw m c_cut (u₁ + 1)) + δ₁ = 0)
    (hp2 : waleckiZMod p m (cycRaw m c_cut u₂) + waleckiZMod p m (cycRaw m c_cut (u₂ + 1)) + δ₂ = 0)
    (h12 : ∀ a b, a ≤ u₁ → u₁ + 3 ≤ b → b ≤ u₂ →
      prefZMod p m (cycEndIdx m c_cut a) ≠ prefZMod p m (cycEndIdx m c_cut b) + δ₁)
    (h23 : ∀ b c, u₁ + 3 ≤ b → b ≤ u₂ → u₂ + 3 ≤ c → c ≤ 2 * m - 1 →
      prefZMod p m (cycEndIdx m c_cut b) + δ₁ ≠ prefZMod p m (cycEndIdx m c_cut c) + δ₁ + δ₂)
    (h13 : ∀ a c, a ≤ u₁ → u₂ + 3 ≤ c → c ≤ 2 * m - 1 →
      prefZMod p m (cycEndIdx m c_cut a) ≠ prefZMod p m (cycEndIdx m c_cut c) + δ₁ + δ₂)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
      x ≠ waleckiZMod p m c₁ ∧ x ≠ waleckiZMod p m c₂) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f : ℕ → ZMod p := fun k => waleckiZMod p m (k5bIdx m c_cut e_idx u₁ u₂ k)
  let l₀ := waleckiSeqAux f (2 * m - 4) 0
  have hnodup : l₀.Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    have hidx := waleckiZMod_inj hp_eq (by omega)
      (k5bIdx_lt hm hc he hgap hu2 (by omega))
      (k5bIdx_lt hm hc he hgap hu2 (by omega)) hab
    exact k5bIdx_inj hm hc hgap hu2 he_mem (by omega) (by omega) hidx
  have hlen : l₀.length = 2 * m - 4 := waleckiSeqAux_length f (2 * m - 4) 0
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk, rfl⟩ := (waleckiSeqAux_mem f (2 * m - 4) 0 x).mp hx
    simp only [zero_add] at *
    have hlt := k5bIdx_lt hm hc he hgap hu2 hk
    have havoid : ∀ idx, (idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂) →
        k5bIdx m c_cut e_idx u₁ u₂ k ≠ idx := by
      intro idx hforb hmatch
      unfold k5bIdx at hmatch
      by_cases hk0 : k = 0
      · rw [if_pos hk0] at hmatch
        rcases hforb with rfl | rfl | rfl | rfl
        · exact he_not_forb.1 hmatch
        · exact he_not_forb.2.1 hmatch
        · exact he_not_forb.2.2.1 hmatch
        · exact he_not_forb.2.2.2 hmatch
      · rw [if_neg hk0] at hmatch
        have hd_lt := dualAdjIdx_lt hm hgap hu2 (j := k - 1) (by omega)
        obtain ⟨av1, av2, av3, av4⟩ := dualAdjIdx_avoids (j := k - 1) hgap
        rcases hforb_cov idx hforb with h | h | h | h | h
        · rw [h] at hmatch; exact cycRaw_ne_cut hc hd_lt hmatch
        · rw [h] at hmatch; exact av1 (cycRaw_inj hc hd_lt (by omega) hmatch)
        · rw [h] at hmatch; exact av2 (cycRaw_inj hc hd_lt (by omega) hmatch)
        · rw [h] at hmatch; exact av3 (cycRaw_inj hc hd_lt (by omega) hmatch)
        · rw [h] at hmatch; exact av4 (cycRaw_inj hc hd_lt (by omega) hmatch)
    rw [hC₀]
    refine ⟨waleckiZMod_ne_zero hp_eq (by omega) hlt, ?_, ?_, ?_, ?_⟩
    · intro h; exact havoid qv (.inl rfl) (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
    · intro h; exact havoid (qv + 1) (.inr (.inl rfl)) (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
    · intro h; exact havoid c₁ (.inr (.inr (.inl rfl))) (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
    · intro h; exact havoid c₂ (.inr (.inr (.inr rfl))) (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
  have hne_idx {a b : ℕ} (ha : a < 2 * m) (hb : b < 2 * m) (hne : a ≠ b) :
      waleckiZMod p m a ≠ waleckiZMod p m b :=
    fun h => hne (waleckiZMod_inj hp_eq (by omega) ha hb h)
  have hCardC₀ : C₀.card = 2 * m - 4 := by
    rw [card_complement_five p hp
      (waleckiZMod p m qv) (waleckiZMod p m (qv + 1)) (waleckiZMod p m c₁) (waleckiZMod p m c₂)
      (waleckiZMod_ne_zero hp_eq (by omega) (by omega))
      (waleckiZMod_ne_zero hp_eq (by omega) (by omega))
      (waleckiZMod_ne_zero hp_eq (by omega) (by omega))
      (waleckiZMod_ne_zero hp_eq (by omega) (by omega))
      (hne_idx (by omega) (by omega) (by omega))
      (hne_idx (by omega) (by omega) hdisj1.1.symm)
      (hne_idx (by omega) (by omega) hdisj2.1.symm)
      (hne_idx (by omega) (by omega) hdisj1.2.symm)
      (hne_idx (by omega) (by omega) hdisj2.2.symm)
      (hne_idx (by omega) (by omega) (by omega)) C₀ hC₀]
    omega
  have hCardL₀ : l₀.toFinset.card = 2 * m - 4 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hCardL₀, ← hCardC₀])
  refine ⟨l₀, hnodup, hEq, ?_⟩
  intro n₁ hn₁ n₂ hn₂ hsum
  rw [hlen] at hn₁ hn₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
  have hs (n : ℕ) (hna : 1 ≤ n) (hnb : n ≤ 2 * m - 4) :
      (l₀.take n).sum = k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ n := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take f (2 * m - 4) n 0 hnb]
    have h := k5bSeqAux_sum (e_idx := e_idx) hp_eq hm hc hgap hu2 hp1 hp2 n 0 (by omega)
    have h0 : k5bFullPref p m c_cut e_idx u₁ u₂ δ₁ δ₂ 0 = 0 := by unfold k5bFullPref; rw [if_pos rfl]
    simpa [h0] using h
  rw [hs n₁ h1a h1b, hs n₂ h2a h2b] at hsum
  unfold k5bFullPref at hsum
  rw [if_neg (by omega), if_neg (by omega)] at hsum
  have hcore : k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (n₁ - 1) =
      k5bCorePref p m c_cut u₁ u₂ δ₁ δ₂ (n₂ - 1) := by linear_combination hsum
  by_cases hlt12 : n₁ - 1 < n₂ - 1
  · exact False.elim (k5bCorePref_lt_inj hp_eq hm hc hgap hu2 h12 h23 h13 hlt12 (by omega) hcore)
  · by_cases hlt21 : n₂ - 1 < n₁ - 1
    · exact False.elim (k5bCorePref_lt_inj hp_eq hm hc hgap hu2 h12 h23 h13 hlt21 (by omega) hcore.symm)
    · omega

def cycOff (m c_cut idx : ℕ) : ℕ :=
  if c_cut + 1 ≤ idx then idx - (c_cut + 1) else idx + 2 * m - (c_cut + 1)

lemma cycOff_le {m c_cut idx : ℕ} (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hi1 : 1 ≤ idx) (hi2 : idx ≤ 2 * m - 2) (hne0 : c_cut ≠ idx) (hne1 : c_cut ≠ idx + 1) :
    cycOff m c_cut idx ≤ 2 * m - 3 := by
  unfold cycOff; split_ifs <;> omega

lemma cycRaw_cycOff {m c_cut idx : ℕ} (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hi1 : 1 ≤ idx) (hi2 : idx ≤ 2 * m - 2) (hne0 : c_cut ≠ idx) :
    cycRaw m c_cut (cycOff m c_cut idx) = idx := by
  unfold cycRaw cycOff; split_ifs <;> omega

lemma cycRaw_cycOff_succ {m c_cut idx : ℕ} (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hi1 : 1 ≤ idx) (hi2 : idx ≤ 2 * m - 2) (hne0 : c_cut ≠ idx) (hne1 : c_cut ≠ idx + 1) :
    cycRaw m c_cut (cycOff m c_cut idx + 1) = idx + 1 := by
  unfold cycRaw cycOff; split_ifs <;> omega

lemma cycOff_gap {m c_cut pA pB : ℕ} (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hA1 : 1 ≤ pA) (hA2 : pA ≤ 2 * m - 2) (hcA0 : c_cut ≠ pA) (hcA1 : c_cut ≠ pA + 1)
    (hB1 : 1 ≤ pB) (hB2 : pB ≤ 2 * m - 2) (hcB0 : c_cut ≠ pB) (hcB1 : c_cut ≠ pB + 1)
    (hdisj : pA + 2 ≤ pB ∨ pB + 2 ≤ pA) :
    cycOff m c_cut pA + 2 ≤ cycOff m c_cut pB ∨ cycOff m c_cut pB + 2 ≤ cycOff m c_cut pA := by
  unfold cycOff; split_ifs <;> omega

lemma k5bApplyOrdered {p m c_cut e_idx pA pB qv c₁ c₂ : ℕ} {δA δB : ZMod p}
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (he : e_idx < 2 * m)
    (hqv_lt : qv + 1 < 2 * m) (hc1_lt : c₁ < c₂) (hc2_lt : c₂ < 2 * m)
    (hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1) (hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1)
    (hA1 : 1 ≤ pA) (hA2 : pA ≤ 2 * m - 2) (hcA0 : c_cut ≠ pA) (hcA1 : c_cut ≠ pA + 1)
    (hB1 : 1 ≤ pB) (hB2 : pB ≤ 2 * m - 2) (hcB0 : c_cut ≠ pB) (hcB1 : c_cut ≠ pB + 1)
    (hu_gap : cycOff m c_cut pA + 2 ≤ cycOff m c_cut pB)
    (he_p : e_idx = pA ∨ e_idx = pA + 1 ∨ e_idx = pB ∨ e_idx = pB + 1)
    (he_not_forb : e_idx ≠ qv ∧ e_idx ≠ qv + 1 ∧ e_idx ≠ c₁ ∧ e_idx ≠ c₂)
    (hcov : ∀ idx, idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂ →
      idx = c_cut ∨ idx = pA ∨ idx = pA + 1 ∨ idx = pB ∨ idx = pB + 1)
    (hsumA : waleckiZMod p m pA + waleckiZMod p m (pA + 1) + δA = 0)
    (hsumB : waleckiZMod p m pB + waleckiZMod p m (pB + 1) + δB = 0)
    (h12 : ∀ a b, a ≤ cycOff m c_cut pA → cycOff m c_cut pA + 3 ≤ b → b ≤ cycOff m c_cut pB →
      prefZMod p m (cycEndIdx m c_cut a) ≠ prefZMod p m (cycEndIdx m c_cut b) + δA)
    (h23 : ∀ b c, cycOff m c_cut pA + 3 ≤ b → b ≤ cycOff m c_cut pB →
      cycOff m c_cut pB + 3 ≤ c → c ≤ 2 * m - 1 →
      prefZMod p m (cycEndIdx m c_cut b) + δA ≠ prefZMod p m (cycEndIdx m c_cut c) + δA + δB)
    (h13 : ∀ a c, a ≤ cycOff m c_cut pA → cycOff m c_cut pB + 3 ≤ c → c ≤ 2 * m - 1 →
      prefZMod p m (cycEndIdx m c_cut a) ≠ prefZMod p m (cycEndIdx m c_cut c) + δA + δB)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
      x ≠ waleckiZMod p m c₁ ∧ x ≠ waleckiZMod p m c₂) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  have hrA0 := cycRaw_cycOff hm hc hA1 hA2 hcA0
  have hrA1 := cycRaw_cycOff_succ hm hc hA1 hA2 hcA0 hcA1
  have hrB0 := cycRaw_cycOff hm hc hB1 hB2 hcB0
  have hrB1 := cycRaw_cycOff_succ hm hc hB1 hB2 hcB0 hcB1
  have hu2 := cycOff_le hm hc hB1 hB2 hcB0 hcB1
  apply k5bMaster_valid (c_cut := c_cut) (e_idx := e_idx)
    (u₁ := cycOff m c_cut pA) (u₂ := cycOff m c_cut pB) (δ₁ := δA) (δ₂ := δB)
    hp hp_eq hm hc he hqv_lt hc1_lt hc2_lt hdisj1 hdisj2 hu_gap hu2
  · rcases he_p with h | h | h | h
    · left; rw [hrA0]; exact h
    · right; left; rw [hrA1]; exact h
    · right; right; left; rw [hrB0]; exact h
    · right; right; right; rw [hrB1]; exact h
  · exact he_not_forb
  · intro idx hforb
    rw [hrA0, hrA1, hrB0, hrB1]
    exact hcov idx hforb
  · rw [hrA0, hrA1]; exact hsumA
  · rw [hrB0, hrB1]; exact hsumB
  · exact h12
  · exact h23
  · exact h13
  · exact hC₀

lemma step1_close_z {m x w : ℕ} (h : Step1Rel m x w) :
    x ≤ w + 2 ∧ w ≤ x + 2 := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ <;> omega

lemma not_step1_of_u_dist {m c_cut u v : ℕ} (hm : 5 ≤ m) (hc : c_cut < 2 * m)
    (hv_le : v ≤ 2 * m - 1) (hd1 : u + 3 ≤ v) (hd2 : v ≤ u + 2 * m - 3) :
    ¬ Step1Rel m (cycEndIdx m c_cut u) (cycEndIdx m c_cut v) ∧
      ¬ Step1Rel m (cycEndIdx m c_cut v) (cycEndIdx m c_cut u) := by
  constructor <;> intro h
  · obtain ⟨h1, h2⟩ := step1_close_z h
    unfold cycEndIdx at h1 h2; split_ifs at h1 h2 <;> omega
  · obtain ⟨h1, h2⟩ := step1_close_z h
    unfold cycEndIdx at h1 h2; split_ifs at h1 h2 <;> omega

lemma k5bWalk_even_nonseam {p m c_cut e_idx qv pB c₁ c₂ : ℕ}
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (he : e_idx < 2 * m)
    (hqv1 : 1 ≤ qv) (hqv2 : qv ≤ 2 * m - 3) (hqv_odd : qv % 2 = 1)
    (hpB1 : 2 ≤ pB) (hpB2 : pB ≤ 2 * m - 2) (hpB_ev : pB % 2 = 0) (hpB_ns : pB ≠ 2 * (m / 2))
    (hc1_lt : c₁ < c₂) (hc2_lt : c₂ < 2 * m)
    (hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1) (hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1)
    (hcA0 : c_cut ≠ qv) (hcA1 : c_cut ≠ qv + 1)
    (hcB0 : c_cut ≠ pB) (hcB1 : c_cut ≠ pB + 1)
    (hAB_disj : qv + 2 ≤ pB ∨ pB + 2 ≤ qv)
    (he_pB : e_idx = pB ∨ e_idx = pB + 1)
    (he_not_forb : e_idx ≠ qv ∧ e_idx ≠ qv + 1 ∧ e_idx ≠ c₁ ∧ e_idx ≠ c₂)
    (hcov : ∀ idx, idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂ →
      idx = c_cut ∨ idx = qv ∨ idx = qv + 1 ∨ idx = pB ∨ idx = pB + 1)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
      x ≠ waleckiZMod p m c₁ ∧ x ≠ waleckiZMod p m c₂) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  have hsum_qv : waleckiZMod p m qv + waleckiZMod p m (qv + 1) + (1 : ZMod p) = 0 := by
    rw [waleckiZMod_odd_pair_sum hp_eq hm hqv1 hqv2 hqv_odd]; ring
  have hsum_pB : waleckiZMod p m pB + waleckiZMod p m (pB + 1) + (-1 : ZMod p) = 0 := by
    rw [waleckiZMod_even_nonseam_pair_sum hp_eq hm hpB1 hpB2 hpB_ev hpB_ns]; ring
  have huA_le := cycOff_le hm hc hqv1 (by omega) hcA0 hcA1
  have huB_le := cycOff_le hm hc (by omega) hpB2 hcB0 hcB1
  rcases cycOff_gap hm hc hqv1 (by omega) hcA0 hcA1 (by omega) hpB2 hcB0 hcB1 hAB_disj with h1 | h2
  · apply k5bApplyOrdered (c_cut := c_cut) (e_idx := e_idx) (pA := qv) (pB := pB)
      (δA := 1) (δB := -1) hp hp_eq hm hc he (by omega) hc1_lt hc2_lt hdisj1 hdisj2
      hqv1 (by omega) hcA0 hcA1 (by omega) hpB2 hcB0 hcB1 h1
      (by rcases he_pB with h | h; exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h)))
      he_not_forb hcov hsum_qv hsum_pB
    · intro a b ha hb1 hb2 heq
      exact (not_step1_of_u_dist (u := a) (v := b) hm hc (by omega) (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq)
    · intro b c hb1 hb2 hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut c) = prefZMod p m (cycEndIdx m c_cut b) + 1 := by
        linear_combination -heq
      exact (not_step1_of_u_dist (u := b) (v := c) hm hc hc2 (by omega) (by omega)).2
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq')
    · intro a c ha hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut a) = prefZMod p m (cycEndIdx m c_cut c) := by
        linear_combination heq
      obtain ⟨ba1, ba2⟩ := cycEndIdx_bounds (by omega) hc (u := a) (by omega)
      obtain ⟨bc1, bc2⟩ := cycEndIdx_bounds (by omega) hc (u := c) (by omega)
      have hz := prefZMod_inj hp_eq (by omega) ba1 ba2 bc1 bc2 heq'
      have hu := cycEndIdx_inj hc (by omega) (by omega) hz
      omega
    · exact hC₀
  · apply k5bApplyOrdered (c_cut := c_cut) (e_idx := e_idx) (pA := pB) (pB := qv)
      (δA := -1) (δB := 1) hp hp_eq hm hc he (by omega) hc1_lt hc2_lt hdisj1 hdisj2
      (by omega) hpB2 hcB0 hcB1 hqv1 (by omega) hcA0 hcA1 h2
      (by rcases he_pB with h | h; exact .inl h; exact .inr (.inl h))
      he_not_forb
      (fun idx hf => by
        rcases hcov idx hf with h | h | h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h)))
      hsum_pB hsum_qv
    · intro a b ha hb1 hb2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut b) = prefZMod p m (cycEndIdx m c_cut a) + 1 := by
        linear_combination -heq
      exact (not_step1_of_u_dist (u := a) (v := b) hm hc (by omega) (by omega) (by omega)).2
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq')
    · intro b c hb1 hb2 hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut b) = prefZMod p m (cycEndIdx m c_cut c) + 1 := by
        linear_combination heq
      exact (not_step1_of_u_dist (u := b) (v := c) hm hc hc2 (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq')
    · intro a c ha hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut a) = prefZMod p m (cycEndIdx m c_cut c) := by
        linear_combination heq
      obtain ⟨ba1, ba2⟩ := cycEndIdx_bounds (by omega) hc (u := a) (by omega)
      obtain ⟨bc1, bc2⟩ := cycEndIdx_bounds (by omega) hc (u := c) (by omega)
      have hz := prefZMod_inj hp_eq (by omega) ba1 ba2 bc1 bc2 heq'
      have hu := cycEndIdx_inj hc (by omega) (by omega) hz
      omega
    · exact hC₀

lemma k5bWalk_odd {p m c_cut e_idx qv pB c₁ c₂ : ℕ}
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (he : e_idx < 2 * m)
    (hqv1 : 1 ≤ qv) (hqv2 : qv ≤ 2 * m - 3) (hqv_odd : qv % 2 = 1)
    (hpB1 : 1 ≤ pB) (hpB2 : pB ≤ 2 * m - 3) (hpB_odd : pB % 2 = 1)
    (hc1_lt : c₁ < c₂) (hc2_lt : c₂ < 2 * m)
    (hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1) (hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1)
    (hcA0 : c_cut ≠ qv) (hcA1 : c_cut ≠ qv + 1)
    (hcB0 : c_cut ≠ pB) (hcB1 : c_cut ≠ pB + 1)
    (hAB_disj : qv + 2 ≤ pB ∨ pB + 2 ≤ qv)
    (he_pB : e_idx = pB ∨ e_idx = pB + 1)
    (he_not_forb : e_idx ≠ qv ∧ e_idx ≠ qv + 1 ∧ e_idx ≠ c₁ ∧ e_idx ≠ c₂)
    (hcov : ∀ idx, idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂ →
      idx = c_cut ∨ idx = qv ∨ idx = qv + 1 ∨ idx = pB ∨ idx = pB + 1)
    (hno2_qv : cycOff m c_cut qv + 2 ≤ cycOff m c_cut pB →
      ∀ a c, a ≤ cycOff m c_cut qv → cycOff m c_cut pB + 3 ≤ c → c ≤ 2 * m - 1 →
        ¬ Step2Rel m (cycEndIdx m c_cut a) (cycEndIdx m c_cut c))
    (hno2_pB : cycOff m c_cut pB + 2 ≤ cycOff m c_cut qv →
      ∀ a c, a ≤ cycOff m c_cut pB → cycOff m c_cut qv + 3 ≤ c → c ≤ 2 * m - 1 →
        ¬ Step2Rel m (cycEndIdx m c_cut a) (cycEndIdx m c_cut c))
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
      x ≠ waleckiZMod p m c₁ ∧ x ≠ waleckiZMod p m c₂) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  have hsum_qv : waleckiZMod p m qv + waleckiZMod p m (qv + 1) + (1 : ZMod p) = 0 := by
    rw [waleckiZMod_odd_pair_sum hp_eq hm hqv1 hqv2 hqv_odd]; ring
  have hsum_pB : waleckiZMod p m pB + waleckiZMod p m (pB + 1) + (1 : ZMod p) = 0 := by
    rw [waleckiZMod_odd_pair_sum hp_eq hm hpB1 hpB2 hpB_odd]; ring
  have huA_le := cycOff_le hm hc hqv1 (by omega) hcA0 hcA1
  have huB_le := cycOff_le hm hc hpB1 (by omega) hcB0 hcB1
  rcases cycOff_gap hm hc hqv1 (by omega) hcA0 hcA1 hpB1 (by omega) hcB0 hcB1 hAB_disj with h1 | h2
  · apply k5bApplyOrdered (c_cut := c_cut) (e_idx := e_idx) (pA := qv) (pB := pB)
      (δA := 1) (δB := 1) hp hp_eq hm hc he (by omega) hc1_lt hc2_lt hdisj1 hdisj2
      hqv1 (by omega) hcA0 hcA1 hpB1 (by omega) hcB0 hcB1 h1
      (by rcases he_pB with h | h; exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h)))
      he_not_forb hcov hsum_qv hsum_pB
    · intro a b ha hb1 hb2 heq
      exact (not_step1_of_u_dist (u := a) (v := b) hm hc (by omega) (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq)
    · intro b c hb1 hb2 hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut b) = prefZMod p m (cycEndIdx m c_cut c) + 1 := by
        linear_combination heq
      exact (not_step1_of_u_dist (u := b) (v := c) hm hc hc2 (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq')
    · intro a c ha hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut a) = prefZMod p m (cycEndIdx m c_cut c) + 2 := by
        linear_combination heq
      exact hno2_qv h1 a c ha hc1 hc2 (step2_of_zmod hp_eq hm hc (by omega) hc2 heq')
    · exact hC₀
  · apply k5bApplyOrdered (c_cut := c_cut) (e_idx := e_idx) (pA := pB) (pB := qv)
      (δA := 1) (δB := 1) hp hp_eq hm hc he (by omega) hc1_lt hc2_lt hdisj1 hdisj2
      hpB1 (by omega) hcB0 hcB1 hqv1 (by omega) hcA0 hcA1 h2
      (by rcases he_pB with h | h; exact .inl h; exact .inr (.inl h))
      he_not_forb
      (fun idx hf => by
        rcases hcov idx hf with h | h | h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h)))
      hsum_pB hsum_qv
    · intro a b ha hb1 hb2 heq
      exact (not_step1_of_u_dist (u := a) (v := b) hm hc (by omega) (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq)
    · intro b c hb1 hb2 hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut b) = prefZMod p m (cycEndIdx m c_cut c) + 1 := by
        linear_combination heq
      exact (not_step1_of_u_dist (u := b) (v := c) hm hc hc2 (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq')
    · intro a c ha hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut a) = prefZMod p m (cycEndIdx m c_cut c) + 2 := by
        linear_combination heq
      exact hno2_pB h2 a c ha hc1 hc2 (step2_of_zmod hp_eq hm hc (by omega) hc2 heq')
    · exact hC₀

lemma k5bWalk_seam {p m c_cut e_idx qv c₁ c₂ : ℕ}
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hc : c_cut < 2 * m) (he : e_idx < 2 * m)
    (hqv1 : 1 ≤ qv) (hqv2 : qv ≤ 2 * m - 3) (hqv_odd : qv % 2 = 1)
    (hc1_lt : c₁ < c₂) (hc2_lt : c₂ < 2 * m)
    (hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1) (hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1)
    (hcA0 : c_cut ≠ qv) (hcA1 : c_cut ≠ qv + 1)
    (hcB0 : c_cut ≠ 2 * (m / 2)) (hcB1 : c_cut ≠ 2 * (m / 2) + 1)
    (hAB_disj : qv + 2 ≤ 2 * (m / 2) ∨ 2 * (m / 2) + 2 ≤ qv)
    (he_pB : e_idx = 2 * (m / 2) ∨ e_idx = 2 * (m / 2) + 1)
    (he_not_forb : e_idx ≠ qv ∧ e_idx ≠ qv + 1 ∧ e_idx ≠ c₁ ∧ e_idx ≠ c₂)
    (hcov : ∀ idx, idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂ →
      idx = c_cut ∨ idx = qv ∨ idx = qv + 1 ∨ idx = 2 * (m / 2) ∨ idx = 2 * (m / 2) + 1)
    (hno_qv : cycOff m c_cut qv + 2 ≤ cycOff m c_cut (2 * (m / 2)) →
      (∀ b c, cycOff m c_cut qv + 3 ≤ b → b ≤ cycOff m c_cut (2 * (m / 2)) →
        cycOff m c_cut (2 * (m / 2)) + 3 ≤ c → c ≤ 2 * m - 1 →
        ¬ Step2Rel m (cycEndIdx m c_cut c) (cycEndIdx m c_cut b)) ∧
      (∀ a c, a ≤ cycOff m c_cut qv → cycOff m c_cut (2 * (m / 2)) + 3 ≤ c → c ≤ 2 * m - 1 →
        ¬ Step1Rel m (cycEndIdx m c_cut c) (cycEndIdx m c_cut a)))
    (hno_seam : cycOff m c_cut (2 * (m / 2)) + 2 ≤ cycOff m c_cut qv →
      (∀ a b, a ≤ cycOff m c_cut (2 * (m / 2)) → cycOff m c_cut (2 * (m / 2)) + 3 ≤ b →
        b ≤ cycOff m c_cut qv →
        ¬ Step2Rel m (cycEndIdx m c_cut b) (cycEndIdx m c_cut a)) ∧
      (∀ a c, a ≤ cycOff m c_cut (2 * (m / 2)) → cycOff m c_cut qv + 3 ≤ c → c ≤ 2 * m - 1 →
        ¬ Step1Rel m (cycEndIdx m c_cut c) (cycEndIdx m c_cut a)))
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
      x ≠ waleckiZMod p m c₁ ∧ x ≠ waleckiZMod p m c₂) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let pB := 2 * (m / 2)
  have hsum_qv : waleckiZMod p m qv + waleckiZMod p m (qv + 1) + (1 : ZMod p) = 0 := by
    rw [waleckiZMod_odd_pair_sum hp_eq hm hqv1 hqv2 hqv_odd]; ring
  have hsum_pB : waleckiZMod p m pB + waleckiZMod p m (pB + 1) + (-2 : ZMod p) = 0 := by
    dsimp only [pB]; rw [waleckiZMod_seam_pair_sum hp_eq hm]; ring
  have huA_le := cycOff_le hm hc hqv1 (by omega) hcA0 hcA1
  have huB_le := cycOff_le hm hc (idx := pB) (by omega) (by omega) hcB0 hcB1
  rcases cycOff_gap hm hc hqv1 (by omega) hcA0 hcA1 (pB := pB) (by omega) (by omega) hcB0 hcB1 hAB_disj with h1 | h2
  · obtain ⟨hn23, hn13⟩ := hno_qv h1
    apply k5bApplyOrdered (c_cut := c_cut) (e_idx := e_idx) (pA := qv) (pB := pB)
      (δA := 1) (δB := -2) hp hp_eq hm hc he (by omega) hc1_lt hc2_lt hdisj1 hdisj2
      hqv1 (by omega) hcA0 hcA1 (by omega) (by omega) hcB0 hcB1 h1
      (by rcases he_pB with h | h; exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h)))
      he_not_forb hcov hsum_qv hsum_pB
    · intro a b ha hb1 hb2 heq
      exact (not_step1_of_u_dist (u := a) (v := b) hm hc (by omega) (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) (by omega) heq)
    · intro b c hb1 hb2 hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut c) = prefZMod p m (cycEndIdx m c_cut b) + 2 := by
        linear_combination -heq
      exact hn23 b c hb1 hb2 hc1 hc2 (step2_of_zmod hp_eq hm hc hc2 (by omega) heq')
    · intro a c ha hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut c) = prefZMod p m (cycEndIdx m c_cut a) + 1 := by
        linear_combination -heq
      exact hn13 a c ha hc1 hc2 (step1_of_zmod hp_eq hm hc hc2 (by omega) heq')
    · exact hC₀
  · obtain ⟨hn12, hn13⟩ := hno_seam h2
    apply k5bApplyOrdered (c_cut := c_cut) (e_idx := e_idx) (pA := pB) (pB := qv)
      (δA := -2) (δB := 1) hp hp_eq hm hc he (by omega) hc1_lt hc2_lt hdisj1 hdisj2
      (by omega) (by omega) hcB0 hcB1 hqv1 (by omega) hcA0 hcA1 h2
      (by rcases he_pB with h | h; exact .inl h; exact .inr (.inl h))
      he_not_forb
      (fun idx hf => by
        rcases hcov idx hf with h | h | h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h)))
      hsum_pB hsum_qv
    · intro a b ha hb1 hb2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut b) = prefZMod p m (cycEndIdx m c_cut a) + 2 := by
        linear_combination -heq
      exact hn12 a b ha hb1 hb2 (step2_of_zmod hp_eq hm hc (by omega) (by omega) heq')
    · intro b c hb1 hb2 hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut b) = prefZMod p m (cycEndIdx m c_cut c) + 1 := by
        linear_combination heq
      exact (not_step1_of_u_dist (u := b) (v := c) hm hc hc2 (by omega) (by omega)).1
        (step1_of_zmod hp_eq hm hc (by omega) hc2 heq')
    · intro a c ha hc1 hc2 heq
      have heq' : prefZMod p m (cycEndIdx m c_cut c) = prefZMod p m (cycEndIdx m c_cut a) + 1 := by
        linear_combination -heq
      exact hn13 a c ha hc1 hc2 (step1_of_zmod hp_eq hm hc hc2 (by omega) heq')
    · exact hC₀

lemma step2_close_z {m x w : ℕ} (h : Step2Rel m x w) :
    x ≤ w + 4 ∧ w ≤ x + 4 := by
  rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _, _, _⟩ <;> omega

lemma cov_c1_pB_c2 {qv c₁ c₂ pB : ℕ} (h2 : c₂ = pB ∨ c₂ = pB + 1) (idx : ℕ)
    (hf : idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂) :
    idx = c₁ ∨ idx = qv ∨ idx = qv + 1 ∨ idx = pB ∨ idx = pB + 1 := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inl rfl
  · rcases h2 with h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))

lemma cov_c2_pB_c1 {qv c₁ c₂ pB : ℕ} (h1 : c₁ = pB ∨ c₁ = pB + 1) (idx : ℕ)
    (hf : idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂) :
    idx = c₂ ∨ idx = qv ∨ idx = qv + 1 ∨ idx = pB ∨ idx = pB + 1 := by
  rcases hf with rfl | rfl | rfl | rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · rcases h1 with h | h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · exact .inl rfl

lemma cycEndIdx_zero_cut {m u : ℕ} (hm : 1 ≤ m) (hu : u ≤ 2 * m - 1) :
    cycEndIdx m 0 u = u + 1 := by
  unfold cycEndIdx; rw [if_pos (by omega)]; omega

lemma k5bIndices_zero_mid {p m qv : ℕ}
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hqv1 : 1 ≤ qv) (hqv2 : qv ≤ 2 * m - 3) (hqv_odd : qv % 2 = 1)
    (hdisj2 : m ≠ qv ∧ m ≠ qv + 1)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
      x ≠ waleckiZMod p m 0 ∧ x ≠ waleckiZMod p m m) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  have hm1 : 1 ≤ m := by omega
  have hoff_qv : cycOff m 0 qv = qv - 1 := by unfold cycOff; rw [if_pos (by omega)]
  by_cases htop1 : qv + 1 < m
  · by_cases hm_odd : m % 2 = 1
    · have hoff_m : cycOff m 0 m = m - 1 := by unfold cycOff; rw [if_pos (by omega)]
      apply k5bWalk_odd (c_cut := 0) (e_idx := m + 1) (qv := qv) (pB := m) (c₁ := 0) (c₂ := m)
        hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
        (by omega) (by omega) hm_odd (by omega) (by omega)
        ⟨by omega, by omega⟩ hdisj2 (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
        (cov_c1_pB_c2 (.inl rfl))
      · rw [hoff_qv, hoff_m]
        intro _ a c ha hc1 hc2 hrel
        rw [cycEndIdx_zero_cut hm1 (u := a) (by omega), cycEndIdx_zero_cut hm1 (u := c) hc2] at hrel
        have hz := step2_close_z hrel; omega
      · rw [hoff_qv, hoff_m]; intro h2; omega
      · exact hC₀
    · have hoff_m1 : cycOff m 0 (m - 1) = m - 2 := by unfold cycOff; rw [if_pos (by omega)]; omega
      apply k5bWalk_odd (c_cut := 0) (e_idx := m - 1) (qv := qv) (pB := m - 1) (c₁ := 0) (c₂ := m)
        hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
        (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨by omega, by omega⟩ hdisj2 (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
        (cov_c1_pB_c2 (.inr (by omega)))
      · rw [hoff_qv, hoff_m1]
        intro _ a c ha hc1 hc2 hrel
        rw [cycEndIdx_zero_cut hm1 (u := a) (by omega), cycEndIdx_zero_cut hm1 (u := c) hc2] at hrel
        have hz := step2_close_z hrel; omega
      · rw [hoff_qv, hoff_m1]; intro h2; omega
      · exact hC₀
  · have htop2 : m < qv := by omega
    by_cases hm_odd : m % 2 = 1
    · have h2a_eq : 2 * (m / 2) = m - 1 := by omega
      have hoff_2a : cycOff m 0 (2 * (m / 2)) = m - 2 := by unfold cycOff; rw [if_pos (by omega)]; omega
      apply k5bWalk_seam (c_cut := 0) (e_idx := 2 * (m / 2)) (qv := qv) (c₁ := 0) (c₂ := m)
        hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd (by omega) (by omega)
        ⟨by omega, by omega⟩ hdisj2 (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
        (cov_c1_pB_c2 (.inr (by omega)))
      · rw [hoff_qv, hoff_2a]; intro h1; omega
      · rw [hoff_qv, hoff_2a]
        intro _
        refine ⟨?_, ?_⟩
        · intro a b ha hb1 hb2 hrel
          rw [cycEndIdx_zero_cut hm1 (u := b) (by omega), cycEndIdx_zero_cut hm1 (u := a) (by omega)] at hrel
          rcases hrel with h | h | h | h | h | h | h <;> omega
        · intro a c ha hc1 hc2 hrel
          rw [cycEndIdx_zero_cut hm1 (u := c) hc2, cycEndIdx_zero_cut hm1 (u := a) (by omega)] at hrel
          have hz := step1_close_z hrel; omega
      · exact hC₀
    · have hoff_m1 : cycOff m 0 (m - 1) = m - 2 := by unfold cycOff; rw [if_pos (by omega)]; omega
      apply k5bWalk_odd (c_cut := 0) (e_idx := m - 1) (qv := qv) (pB := m - 1) (c₁ := 0) (c₂ := m)
        hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
        (by omega) (by omega) (by omega) (by omega) (by omega)
        ⟨by omega, by omega⟩ hdisj2 (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
        (cov_c1_pB_c2 (.inr (by omega)))
      · rw [hoff_qv, hoff_m1]; intro h1; omega
      · rw [hoff_qv, hoff_m1]
        intro _ a c ha hc1 hc2 hrel
        rw [cycEndIdx_zero_cut hm1 (u := a) (by omega), cycEndIdx_zero_cut hm1 (u := c) hc2] at hrel
        have hz := step2_close_z hrel; omega
      · exact hC₀

lemma k5bIndices_mirror {p m qv c₁ c₂ : ℕ}
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hqv1 : 1 ≤ qv) (hqv2 : qv ≤ 2 * m - 3) (hqv_odd : qv % 2 = 1)
    (hc1a : 1 ≤ c₁) (hc1b : c₁ ≤ m - 1) (hc2_eq : c₂ = 2 * m - c₁)
    (hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1) (hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
      x ≠ waleckiZMod p m c₁ ∧ x ≠ waleckiZMod p m c₂) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  by_cases htop0 : qv + 1 < c₁
  · by_cases hc2_odd : c₂ % 2 = 1
    · by_cases hseam : c₂ - 1 = 2 * (m / 2)
      · have hc1_val : c₁ = m - 1 := by omega
        have hoff_qv : cycOff m c₁ qv = qv + m := by unfold cycOff; rw [if_neg (by omega)]; omega
        have hoff_2a : cycOff m c₁ (2 * (m / 2)) = 0 := by unfold cycOff; rw [if_pos (by omega)]; omega
        apply k5bWalk_seam (c_cut := c₁) (e_idx := 2 * (m / 2)) (qv := qv) (c₁ := c₁) (c₂ := c₂)
          hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd (by omega) (by omega)
          hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
          (cov_c1_pB_c2 (.inr (by omega)))
        · rw [hoff_qv, hoff_2a]; intro h1; omega
        · rw [hoff_qv, hoff_2a]
          intro _
          refine ⟨?_, ?_⟩
          · intro a b ha hb1 hb2 hrel
            have ha0 : a = 0 := by omega
            subst ha0; rw [cycEndIdx_zero (by omega)] at hrel
            rcases hrel with h | h | h | h | h | h | h <;> (unfold cycEndIdx at h; split_ifs at h <;> omega)
          · intro a c ha hc1 hc2 hrel
            have ha0 : a = 0 := by omega
            subst ha0; rw [cycEndIdx_zero (by omega)] at hrel
            rcases hrel with h | h | h | h <;> (unfold cycEndIdx at h; split_ifs at h <;> omega)
        · exact hC₀
      · exact k5bWalk_even_nonseam (c_cut := c₁) (e_idx := c₂ - 1) (qv := qv) (pB := c₂ - 1)
          hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
          (by omega) (by omega) (by omega) hseam (by omega) (by omega)
          hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
          (Or.inl (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
          (cov_c1_pB_c2 (.inr (by omega))) C₀ hC₀
    · exact k5bWalk_even_nonseam (c_cut := c₁) (e_idx := c₂ + 1) (qv := qv) (pB := c₂)
        hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) (Or.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
        (cov_c1_pB_c2 (.inl rfl)) C₀ hC₀
  · by_cases htop1 : qv + 1 < c₂
    · have hc1_gt : c₁ < qv := by omega
      by_cases hc1_odd : c₁ % 2 = 1
      · by_cases hln2 : qv + 2 < c₂
        · exact k5bWalk_even_nonseam (c_cut := c₁) (e_idx := c₂ - 1) (qv := qv) (pB := c₂ - 1)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c1_pB_c2 (.inr (by omega))) C₀ hC₀
        · have hqv_eq : qv + 2 = c₂ := by omega
          have hoff_qv : cycOff m c₂ qv = 2 * m - 3 := by unfold cycOff; rw [if_neg (by omega)]; omega
          have hoff_c1 : cycOff m c₂ c₁ = c₁ + 2 * m - (c₂ + 1) := by
            unfold cycOff; rw [if_neg (by omega)]
          apply k5bWalk_odd (c_cut := c₂) (e_idx := c₁ + 1) (qv := qv) (pB := c₁) (c₁ := c₁) (c₂ := c₂)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
            hc1a (by omega) hc1_odd (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (Or.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c2_pB_c1 (.inl rfl))
          · rw [hoff_qv, hoff_c1]; intro h1; omega
          · rw [hoff_qv]; intro _ _ c _ hc1 hc2 _; omega
          · exact hC₀
      · by_cases hln1 : c₁ + 1 < qv
        · exact k5bWalk_even_nonseam (c_cut := c₂) (e_idx := c₁ + 1) (qv := qv) (pB := c₁)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (Or.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c2_pB_c1 (.inl rfl)) C₀ hC₀
        · have hqv_eq : c₁ + 1 = qv := by omega
          have hoff_qv : cycOff m c₁ qv = 0 := by unfold cycOff; rw [if_pos (by omega)]; omega
          have hoff_c2 : cycOff m c₁ (c₂ - 1) = c₂ - c₁ - 2 := by
            unfold cycOff; rw [if_pos (by omega)]; omega
          apply k5bWalk_odd (c_cut := c₁) (e_idx := c₂ - 1) (qv := qv) (pB := c₂ - 1) (c₁ := c₁) (c₂ := c₂)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
            (by omega) (by omega) (by omega) (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c1_pB_c2 (.inr (by omega)))
          · rw [hoff_qv, hoff_c2]
            intro _ a c ha hc1 hc2 hrel
            have ha0 : a = 0 := by omega
            subst ha0; rw [cycEndIdx_zero (by omega)] at hrel
            rcases hrel with h | h | h | h | h | h | h <;> (unfold cycEndIdx at h; split_ifs at h <;> omega)
          · rw [hoff_qv, hoff_c2]; intro h2; omega
          · exact hC₀
    · have htop2 : c₂ < qv := by omega
      by_cases hc1_odd : c₁ % 2 = 1
      · by_cases hseam : c₂ - 1 = 2 * (m / 2)
        · have hc1_val : c₁ = m - 1 := by omega
          have hoff_qv : cycOff m c₁ qv = qv - m := by unfold cycOff; rw [if_pos (by omega)]; omega
          have hoff_2a : cycOff m c₁ (2 * (m / 2)) = 0 := by unfold cycOff; rw [if_pos (by omega)]; omega
          apply k5bWalk_seam (c_cut := c₁) (e_idx := 2 * (m / 2)) (qv := qv) (c₁ := c₁) (c₂ := c₂)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c1_pB_c2 (.inr (by omega)))
          · rw [hoff_qv, hoff_2a]; intro h1; omega
          · rw [hoff_qv, hoff_2a]
            intro _
            refine ⟨?_, ?_⟩
            · intro a b ha hb1 hb2 hrel
              have ha0 : a = 0 := by omega
              subst ha0; rw [cycEndIdx_zero (by omega)] at hrel
              rcases hrel with h | h | h | h | h | h | h <;> (unfold cycEndIdx at h; split_ifs at h <;> omega)
            · intro a c ha hc1 hc2 hrel
              have ha0 : a = 0 := by omega
              subst ha0; rw [cycEndIdx_zero (by omega)] at hrel
              rcases hrel with h | h | h | h <;> (unfold cycEndIdx at h; split_ifs at h <;> omega)
          · exact hC₀
        · exact k5bWalk_even_nonseam (c_cut := c₁) (e_idx := c₂ - 1) (qv := qv) (pB := c₂ - 1)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
            (by omega) (by omega) (by omega) hseam (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (Or.inl rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c1_pB_c2 (.inr (by omega))) C₀ hC₀
      · by_cases hseam : c₁ = 2 * (m / 2)
        · have hc2_val : c₂ = m + 1 := by omega
          have hoff_qv : cycOff m c₂ qv = qv - (m + 2) := by unfold cycOff; rw [if_pos (by omega)]; omega
          have hoff_2a : cycOff m c₂ (2 * (m / 2)) = 2 * m - 3 := by
            unfold cycOff; rw [if_neg (by omega)]; omega
          apply k5bWalk_seam (c_cut := c₂) (e_idx := 2 * (m / 2) + 1) (qv := qv) (c₁ := c₁) (c₂ := c₂)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (Or.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c2_pB_c1 (.inl (by omega)))
          · rw [hoff_qv, hoff_2a]
            intro _
            exact ⟨fun _ _ _ _ hc1 hc2 _ => by omega, fun _ _ _ hc1 hc2 _ => by omega⟩
          · rw [hoff_qv, hoff_2a]; intro h2; omega
          · exact hC₀
        · exact k5bWalk_even_nonseam (c_cut := c₂) (e_idx := c₁ + 1) (qv := qv) (pB := c₁)
            hp hp_eq hm (by omega) (by omega) hqv1 hqv2 hqv_odd
            (by omega) (by omega) (by omega) hseam (by omega) (by omega)
            hdisj1 hdisj2 (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega)) (Or.inr rfl) ⟨by omega, by omega, by omega, by omega⟩
            (cov_c2_pB_c1 (.inl rfl)) C₀ hC₀

lemma neg_one_pair_nat_sum {p m e1 e2 : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (he1a : 1 ≤ e1) (he1b : e1 ≤ 2 * m - 1)
    (he2a : 1 ≤ e2) (he2b : e2 ≤ 2 * m - 1)
    (hcast : 1 + ((e1 : ℕ) : ZMod p) + ((e2 : ℕ) : ZMod p) = 0) :
    e1 + e2 = 2 * m := by
  let _ : NeZero p := ⟨by omega⟩
  let s : ℕ := 1 + e1 + e2
  have hc : ((s : ℕ) : ZMod p) = 0 := by
    dsimp only [s]; simpa [Nat.cast_add, Nat.cast_one] using hcast
  have hv := congrArg ZMod.val hc
  have hmod : s % p = 0 := by simpa [ZMod.val_natCast] using hv
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  dsimp only [s] at hq
  by_cases hq0 : q = 0
  · subst hq0; omega
  · by_cases hq1 : q = 1
    · subst hq1; omega
    · have hq2 : 2 ≤ q := by omega
      have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
      omega

lemma opp_sum_nat_eq_odd {p m e1 e2 : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (he1a : 1 ≤ e1) (he1b : e1 ≤ 2 * m)
    (he2a : 1 ≤ e2) (he2b : e2 ≤ 2 * m)
    (hcast : ((e1 : ℕ) : ZMod p) + ((e2 : ℕ) : ZMod p) = 0) :
    e1 + e2 = 2 * m + 1 := by
  let _ : NeZero p := ⟨by omega⟩
  let s : ℕ := e1 + e2
  have hc : ((s : ℕ) : ZMod p) = 0 := by dsimp only [s]; simpa [Nat.cast_add] using hcast
  have hv := congrArg ZMod.val hc
  have hmod : s % p = 0 := by simpa [ZMod.val_natCast] using hv
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  dsimp only [s] at hq
  by_cases hq0 : q = 0
  · subst hq0; omega
  · by_cases hq1 : q = 1
    · subst hq1; omega
    · have hq2 : 2 ≤ q := by omega
      have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
      omega

lemma canonical_k5b_valid {p m : ℕ} (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (v₀ w₀ : ZMod p)
    (hv0 : v₀ ≠ 0) (hw0 : w₀ ≠ 0)
    (hv1 : v₀ ≠ 1) (hw1 : w₀ ≠ 1)
    (hvm1 : v₀ ≠ -1) (hwm1 : w₀ ≠ -1)
    (hvw : v₀ ≠ w₀) (hvw_sum : v₀ + w₀ ≠ 0)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ v₀ ∧ x ≠ w₀) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let d : ZMod p := -(v₀ + w₀)
  have hd0 : d ≠ 0 := neg_ne_zero.mpr hvw_sum
  have h1m1 : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h
    exact natCast_ne_zero_of_lt (by omega) (by omega) h2
  let v' : ZMod p := v₀ / d
  let w' : ZMod p := w₀ / d
  let a' : ZMod p := 1 / d
  let b' : ZMod p := (-1 : ZMod p) / d
  have hne_div {q₁ q₂ : ZMod p} (hq : q₁ ≠ q₂) : q₁ / d ≠ q₂ / d := by
    intro h
    have h' := congrArg (fun z : ZMod p => z * d) h
    simp only [div_mul_cancel₀ _ hd0] at h'
    exact hq h'
  have hU := waleckiList_toFinset hp_eq (by omega)
  have hmem (z : ZMod p) (hz : z ≠ 0) : ∃ i, i < 2 * m ∧ waleckiZMod p m i = z := by
    have hzL : z ∈ waleckiList p m := by
      rw [← List.mem_toFinset, hU]
      exact Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩
    obtain ⟨i, hi, heq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 z).mp hzL
    simp only [zero_add] at heq
    exact ⟨i, hi, heq⟩
  obtain ⟨iv, hiv_lt, hiv_eq⟩ := hmem v' (div_ne_zero hv0 hd0)
  obtain ⟨iw, hiw_lt, hiw_eq⟩ := hmem w' (div_ne_zero hw0 hd0)
  obtain ⟨ia, hia_lt, hia_eq⟩ := hmem a' (div_ne_zero one_ne_zero hd0)
  obtain ⟨ib, hib_lt, hib_eq⟩ := hmem b' (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hd0)
  have hiv_ne_last : elemNat m iv ≠ 2 * m := by
    intro htop
    have hv_m1 : v' + 1 = 0 := by
      have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
      rw [← hiv_eq]; simpa [waleckiZMod, htop, Nat.cast_add, Nat.cast_one] using hc
    have hmul := congrArg (fun z : ZMod p => z * d) hv_m1
    have hlin : v₀ + d = 0 := by simpa [v', add_mul, div_mul_cancel₀ _ hd0] using hmul
    exact hw0 (by dsimp only [d] at hlin; linear_combination -hlin)
  have hiw_ne_last : elemNat m iw ≠ 2 * m := by
    intro htop
    have hw_m1 : w' + 1 = 0 := by
      have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
      rw [← hiw_eq]; simpa [waleckiZMod, htop, Nat.cast_add, Nat.cast_one] using hc
    have hmul := congrArg (fun z : ZMod p => z * d) hw_m1
    have hlin : w₀ + d = 0 := by simpa [w', add_mul, div_mul_cancel₀ _ hd0] using hmul
    exact hv0 (by dsimp only [d] at hlin; linear_combination -hlin)
  have hvw_sum_z : 1 + waleckiZMod p m iv + waleckiZMod p m iw = 0 := by
    rw [hiv_eq, hiw_eq]
    apply mul_right_cancel₀ hd0
    calc (1 + v' + w') * d = d + v₀ + w₀ := by
          dsimp only [v', w']; rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ hd0, div_mul_cancel₀ _ hd0]
      _ = 0 * d := by dsimp only [d]; ring
  have hab_sum_z : waleckiZMod p m ia + waleckiZMod p m ib = 0 := by
    rw [hia_eq, hib_eq]
    apply mul_right_cancel₀ hd0
    calc (a' + b') * d = 1 + (-1 : ZMod p) := by
          dsimp only [a', b']; rw [add_mul, div_mul_cancel₀ _ hd0, div_mul_cancel₀ _ hd0]
      _ = 0 * d := by ring
  obtain ⟨bv1, bv2⟩ := elemNat_bounds (by omega) hiv_lt
  obtain ⟨bw1, bw2⟩ := elemNat_bounds (by omega) hiw_lt
  obtain ⟨ba1, ba2⟩ := elemNat_bounds (by omega) hia_lt
  obtain ⟨bb1, bb2⟩ := elemNat_bounds (by omega) hib_lt
  have hvw_nat : elemNat m iv + elemNat m iw = 2 * m :=
    neg_one_pair_nat_sum hp_eq hm bv1 (by omega) bw1 (by omega) hvw_sum_z
  have hab_nat : elemNat m ia + elemNat m ib = 2 * m + 1 :=
    opp_sum_nat_eq_odd hp_eq hm ba1 (by omega) bb1 (by omega) hab_sum_z
  have hiv_ne_iw : iv ≠ iw := by
    intro h
    have hz : v' = w' := by rw [← hiv_eq, ← hiw_eq, h]
    dsimp only [v', w'] at hz
    exact hne_div hvw hz
  have hia_ne_ib : ia ≠ ib := by
    intro h
    have hz : a' = b' := by rw [← hia_eq, ← hib_eq, h]
    dsimp only [a', b'] at hz
    exact hne_div h1m1 hz
  let qv := min iv iw
  let qw := max iv iw
  have hq_lt : qv < qw := by dsimp only [qv, qw]; omega
  have hqw_lt : qw < 2 * m := by dsimp only [qw]; omega
  have hq_sum : elemNat m qv + elemNat m qw = 2 * m := by
    dsimp only [qv, qw]
    by_cases h : iv ≤ iw
    · rw [min_eq_left h, max_eq_right h]; exact hvw_nat
    · rw [min_eq_right (by omega), max_eq_left (by omega)]; omega
  obtain ⟨hqv1, hqv2, hqv_odd, hqw_eq⟩ := elemNat_adj_of_sum_two_mul_any hm hq_lt hqw_lt hq_sum
  let c₁ := min ia ib
  let c₂ := max ia ib
  have hc_lt : c₁ < c₂ := by dsimp only [c₁, c₂]; omega
  have hc2_lt : c₂ < 2 * m := by dsimp only [c₂]; omega
  have hc_sum : elemNat m c₁ + elemNat m c₂ = 2 * m + 1 := by
    dsimp only [c₁, c₂]
    by_cases h : ia ≤ ib
    · rw [min_eq_left h, max_eq_right h]; exact hab_nat
    · rw [min_eq_right (by omega), max_eq_left (by omega)]; omega
  have hpair_vw : (waleckiZMod p m qv = v' ∧ waleckiZMod p m (qv + 1) = w') ∨
      (waleckiZMod p m qv = w' ∧ waleckiZMod p m (qv + 1) = v') := by
    rw [← hqw_eq]; dsimp only [qv, qw]
    by_cases h : iv ≤ iw
    · left; rw [min_eq_left h, max_eq_right h]; exact ⟨hiv_eq, hiw_eq⟩
    · right; rw [min_eq_right (by omega), max_eq_left (by omega)]; exact ⟨hiw_eq, hiv_eq⟩
  have hpair_ab : (waleckiZMod p m c₁ = a' ∧ waleckiZMod p m c₂ = b') ∨
      (waleckiZMod p m c₁ = b' ∧ waleckiZMod p m c₂ = a') := by
    dsimp only [c₁, c₂]
    by_cases h : ia ≤ ib
    · left; rw [min_eq_left h, max_eq_right h]; exact ⟨hia_eq, hib_eq⟩
    · right; rw [min_eq_right (by omega), max_eq_left (by omega)]; exact ⟨hib_eq, hia_eq⟩
  have hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1 := by
    constructor <;> intro heq
    · have hz : waleckiZMod p m c₁ = waleckiZMod p m qv := by rw [heq]
      rcases hpair_ab with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hpair_vw with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hv1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hw1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hvm1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hwm1.symm hz
    · have hz : waleckiZMod p m c₁ = waleckiZMod p m (qv + 1) := by rw [heq]
      rcases hpair_ab with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hpair_vw with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hw1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hv1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hwm1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hvm1.symm hz
  have hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1 := by
    constructor <;> intro heq
    · have hz : waleckiZMod p m c₂ = waleckiZMod p m qv := by rw [heq]
      rcases hpair_ab with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hpair_vw with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hvm1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hwm1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hv1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hw1.symm hz
    · have hz : waleckiZMod p m c₂ = waleckiZMod p m (qv + 1) := by rw [heq]
      rcases hpair_ab with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rcases hpair_vw with ⟨_, h2⟩ | ⟨_, h2⟩
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hwm1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hvm1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hw1.symm hz
      · rw [h1, h2] at hz; dsimp only [a', b', v', w'] at hz; exact hne_div hv1.symm hz
  let C₀ : Finset (ZMod p) := Finset.univ.filter (fun x => d * x ∈ C)
  have hmul (x y : ZMod p) : d * x = y ↔ x = y / d := by rw [eq_div_iff hd0, mul_comm d x]
  have hC₀ (x : ZMod p) :
      x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
        x ≠ waleckiZMod p m c₁ ∧ x ≠ waleckiZMod p m c₂ := by
    simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, hC, Ne, hmul, zero_div]
    rcases hpair_vw with ⟨hvq, hwq⟩ | ⟨hwq, hvq⟩ <;>
      rcases hpair_ab with ⟨hac, hbc⟩ | ⟨hbc, hac⟩
    · rw [hvq, hwq, hac, hbc]; dsimp only [v', w', a', b']
      exact ⟨fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g3, g4, g1, g2⟩,
        fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g3, g4, g1, g2⟩⟩
    · rw [hvq, hwq, hac, hbc]; dsimp only [v', w', a', b']
      exact ⟨fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g3, g4, g2, g1⟩,
        fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g4, g3, g1, g2⟩⟩
    · rw [hvq, hwq, hac, hbc]; dsimp only [v', w', a', b']
      exact ⟨fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g4, g3, g1, g2⟩,
        fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g3, g4, g2, g1⟩⟩
    · rw [hvq, hwq, hac, hbc]; dsimp only [v', w', a', b']
      exact ⟨fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g4, g3, g2, g1⟩,
        fun ⟨g0, g1, g2, g3, g4⟩ => ⟨g0, g4, g3, g2, g1⟩⟩
  have hl₀ : ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
    rcases elemNat_mirror_or_zero_mid hm hc_lt hc2_lt hc_sum with ⟨hc0, hcm⟩ | ⟨hc1a, hc1b, hc2_eq⟩
    · have hdisj_m : m ≠ qv ∧ m ≠ qv + 1 := by rw [← hcm]; exact hdisj2
      have hC₀_m : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m qv ∧ x ≠ waleckiZMod p m (qv + 1) ∧
          x ≠ waleckiZMod p m 0 ∧ x ≠ waleckiZMod p m m := by
        intro x; rw [hC₀ x, hc0, hcm]
      exact k5bIndices_zero_mid hp hp_eq hm hqv1 hqv2 hqv_odd hdisj_m C₀ hC₀_m
    · exact k5bIndices_mirror hp hp_eq hm hqv1 hqv2 hqv_odd hc1a hc1b hc2_eq hdisj1 hdisj2 C₀ hC₀
  obtain ⟨l₀, hnodup, hset, hprefix⟩ := hl₀
  have hinj : Function.Injective (fun x : ZMod p => d * x) := fun _ _ h => mul_left_cancel₀ hd0 h
  have hsum_d (L : List (ZMod p)) : (L.map (fun x => d * x)).sum = d * L.sum := by
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l₀.map (fun x => d * x), hnodup.map hinj, ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyC₀ : y ∈ C₀ := by rw [← hset, List.mem_toFinset]; exact hy
      exact (Finset.mem_filter.mp hyC₀).2
    · intro hx
      refine ⟨x / d, ?_, mul_div_cancel₀ x hd0⟩
      rw [← List.mem_toFinset, hset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_div_cancel₀ x hd0]; exact hx⟩
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum_d, hsum_d] at h
    exact hprefix n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hd0 h)

lemma scale_any_antipodal_quad {p m : ℕ} (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (a r s : ZMod p)
    (ha0 : a ≠ 0) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (hra : r ≠ a) (hrna : r ≠ -a) (hsa : s ≠ a) (hsna : s ≠ -a)
    (hrs : r ≠ s) (hrs_sum : r + s ≠ 0)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ a ∧ x ≠ -a ∧ x ≠ r ∧ x ≠ s) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let v₀ : ZMod p := r / a
  let w₀ : ZMod p := s / a
  have hne_div {q₁ q₂ : ZMod p} (hq : q₁ ≠ q₂) : q₁ / a ≠ q₂ / a := by
    intro h
    have h' := congrArg (fun z : ZMod p => z * a) h
    simp only [div_mul_cancel₀ _ ha0] at h'
    exact hq h'
  have hv1 : v₀ ≠ 1 := by rw [← div_self ha0]; exact hne_div hra
  have hw1 : w₀ ≠ 1 := by rw [← div_self ha0]; exact hne_div hsa
  have hneg_div : (-a) / a = (-1 : ZMod p) := by rw [neg_div, div_self ha0]
  have hvm1 : v₀ ≠ -1 := by rw [← hneg_div]; exact hne_div hrna
  have hwm1 : w₀ ≠ -1 := by rw [← hneg_div]; exact hne_div hsna
  have hvw_sum : v₀ + w₀ ≠ 0 := by
    intro h0
    have h' := congrArg (fun z : ZMod p => z * a) h0
    have hlin : r + s = 0 := by
      simpa [v₀, w₀, add_mul, div_mul_cancel₀ _ ha0] using h'
    exact hrs_sum hlin
  let C₁ : Finset (ZMod p) := Finset.univ.filter (fun x => a * x ∈ C)
  have hmul (x y : ZMod p) : a * x = y ↔ x = y / a := by rw [eq_div_iff ha0, mul_comm a x]
  have hC₁ (x : ZMod p) :
      x ∈ C₁ ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ v₀ ∧ x ≠ w₀ := by
    simp only [C₁, Finset.mem_filter, Finset.mem_univ, true_and, hC, Ne, hmul, zero_div,
      div_self ha0, hneg_div]
    rfl
  obtain ⟨l₁, hnodup, hset, hprefix⟩ :=
    canonical_k5b_valid hp hp_eq hm v₀ w₀ (div_ne_zero hr0 ha0) (div_ne_zero hs0 ha0)
      hv1 hw1 hvm1 hwm1 (hne_div hrs) hvw_sum C₁ hC₁
  have hinj : Function.Injective (fun x : ZMod p => a * x) := fun _ _ h => mul_left_cancel₀ ha0 h
  have hsum_a (L : List (ZMod p)) : (L.map (fun x => a * x)).sum = a * L.sum := by
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l₁.map (fun x => a * x), hnodup.map hinj, ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyC₁ : y ∈ C₁ := by rw [← hset, List.mem_toFinset]; exact hy
      exact (Finset.mem_filter.mp hyC₁).2
    · intro hx
      refine ⟨x / a, ?_, mul_div_cancel₀ x ha0⟩
      rw [← List.mem_toFinset, hset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_div_cancel₀ x ha0]; exact hx⟩
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum_a, hsum_a] at h
    exact hprefix n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ ha0 h)


lemma elemNat_one {m : ℕ} (hm : 2 ≤ m) : elemNat m 1 = 1 := by
  unfold elemNat; dsimp only []
  rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]

lemma zs_elemNat_adj_of_sum_two_mul_any {m ip iq : ℕ} (hm : 5 ≤ m)
    (hlt : ip < iq) (hq : iq < 2 * m)
    (hsum : elemNat m ip + elemNat m iq = 2 * m) :
    1 ≤ ip ∧ ip ≤ 2 * m - 3 ∧ iq = ip + 1 := by
  unfold elemNat at hsum; dsimp only [] at hsum; split_ifs at hsum <;> omega

lemma elemNat_adj_of_sum_two_mul_add_two {m iq jq : ℕ} (hm : 5 ≤ m)
    (hiq1 : 1 ≤ iq) (hlt : iq < jq) (hjq : jq < 2 * m)
    (hsum : elemNat m iq + elemNat m jq = 2 * m + 2) :
    2 ≤ iq ∧ iq ≤ 2 * m - 2 ∧ jq = iq + 1 := by
  unfold elemNat at hsum; dsimp only [] at hsum; split_ifs at hsum <;> omega

lemma prefNat_ne_add_one_of_far {m x w : ℕ} (hm : 5 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (hfar : x + 3 ≤ w ∨ w + 3 ≤ x) :
    prefNat m x ≠ prefNat m w + 1 := by
  intro heq
  unfold prefNat at heq; dsimp only [] at heq; split_ifs at heq <;> omega

lemma waleckiZMod_zero_two_mul_add_one {p m : ℕ} (hp_eq : p = 2 * m + 1) :
    2 * waleckiZMod p m 0 + 1 = 0 := by
  have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  simpa [waleckiZMod, elemNat_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hc

lemma waleckiZMod_one {p m : ℕ} (hm : 2 ≤ m) : waleckiZMod p m 1 = 1 := by
  simp [waleckiZMod, elemNat_one hm]

lemma waleckiZMod_last_add_one {p m : ℕ} (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m) :
    waleckiZMod p m (2 * m - 1) + 1 = 0 := by
  have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  simpa [waleckiZMod, elemNat_last hm, Nat.cast_add, Nat.cast_one] using hc

lemma prefZMod_ne_add_one_of_far {p m x w : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (hfar : x + 3 ≤ w ∨ w + 3 ≤ x) :
    prefZMod p m x ≠ prefZMod p m w + 1 := by
  let _ : NeZero p := ⟨by omega⟩
  intro heq
  have hltx : prefNat m x < p := by have := prefNat_lt (by omega) hx1 hx2; omega
  have hltw : prefNat m w < p := by have := prefNat_lt (by omega) hw1 hw2; omega
  by_cases hw_top : prefNat m w = 2 * m
  · have hw_idx : w = 2 * m - 2 := prefNat_eq_two_mul_imp hm hw1 hw2 hw_top
    have hzero_rhs : prefZMod p m w + 1 = 0 := by
      have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
      simpa [prefZMod, hw_top, Nat.cast_add, Nat.cast_one] using hc
    rw [hzero_rhs] at heq
    have hx_eq : prefZMod p m x = prefZMod p m (2 * m) := by
      rw [heq, prefZMod_two_mul (by omega)]
    have hx_idx : x = 2 * m :=
      prefZMod_inj hp_eq (by omega) hx1 hx2 (by omega) (by omega) hx_eq
    omega
  · have hw_lt2 : prefNat m w + 1 < p := by omega
    have heq' : ((prefNat m x : ℕ) : ZMod p) = ((prefNat m w + 1 : ℕ) : ZMod p) := by
      simpa [prefZMod, Nat.cast_add, Nat.cast_one] using heq
    have hv : (prefNat m x) % p = (prefNat m w + 1) % p := by
      simpa only [ZMod.val_natCast] using congrArg ZMod.val heq'
    have hnat : prefNat m x = prefNat m w + 1 := by
      simpa only [Nat.mod_eq_of_lt hltx, Nat.mod_eq_of_lt hw_lt2] using hv
    exact prefNat_ne_add_one_of_far hm hx1 hx2 hw1 hw2 hfar hnat

lemma waleckiSeqAux_base_sum {p m : ℕ} (n k : ℕ) (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m)
    (hbound : k + n ≤ 2 * m) :
    prefZMod p m k + (waleckiSeqAux (waleckiZMod p m) n k).sum = prefZMod p m (k + n) := by
  induction n generalizing k with
  | zero => simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    rw [← add_assoc, prefNat_step_zmod hp_eq hm (by omega), ih (k + 1) (by omega)]
    congr 1; omega

lemma nodup_toFinset_sum_id {p : ℕ} :
    ∀ (l : List (ZMod p)), l.Nodup → l.toFinset.sum id = l.sum
  | [], _ => by simp
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    simp only [List.toFinset_cons]
    rw [Finset.sum_insert (by simpa [List.mem_toFinset] using h.1)]
    rw [nodup_toFinset_sum_id xs h.2]
    rfl

lemma univ_erase_zero_sum_eq_zero {p m : ℕ} [NeZero p] (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) :
    ((Finset.univ : Finset (ZMod p)).erase 0).sum id = 0 := by
  rw [← waleckiList_toFinset hp_eq hm, nodup_toFinset_sum_id _ (waleckiList_nodup hp_eq hm)]
  have h := waleckiSeqAux_base_sum (2 * m) 0 hp_eq hm (by omega)
  rw [prefZMod_zero, zero_add, zero_add, prefZMod_two_mul hm] at h
  exact h

lemma pos_one_pair_nat_sum {p m f1 f2 : ℕ} (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hf1a : 2 ≤ f1) (hf1b : f1 ≤ 2 * m)
    (hf2a : 2 ≤ f2) (hf2b : f2 ≤ 2 * m)
    (hcast : ((f1 : ℕ) : ZMod p) + ((f2 : ℕ) : ZMod p) = 1) :
    f1 + f2 = 2 * m + 2 := by
  let _ : NeZero p := ⟨by omega⟩
  let s : ℕ := f1 + f2 + 2 * m
  have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  have hc : ((s : ℕ) : ZMod p) = 0 := by
    dsimp only [s]
    calc
      ((f1 + f2 + 2 * m : ℕ) : ZMod p)
          = (((f1 : ℕ) : ZMod p) + ((f2 : ℕ) : ZMod p)) + ((2 * m : ℕ) : ZMod p) := by
            push_cast; ring
      _ = 1 + ((2 * m : ℕ) : ZMod p) := by rw [hcast]
      _ = ((2 * m + 1 : ℕ) : ZMod p) := by push_cast; ring
      _ = 0 := hp0
  have hv := congrArg ZMod.val hc
  have hmod : s % p = 0 := by simpa [ZMod.val_natCast] using hv
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  dsimp only [s] at hq
  by_cases hq0 : q = 0
  · subst hq0; omega
  · by_cases hq1 : q = 1
    · subst hq1; omega
    · by_cases hq2 : q = 2
      · subst hq2; omega
      · have hq3 : 3 ≤ q := by omega
        have hmul : p * 3 ≤ p * q := Nat.mul_le_mul_left p hq3
        omega

def zsDualAdjIdx (r₁ r₂ k : ℕ) : ℕ :=
  if k < r₁ then k
  else if k < r₂ - 2 then k + 2
  else k + 4

def dualAdjPrefZMod (p m r₁ r₂ : ℕ) (δ : ZMod p) (n : ℕ) : ZMod p :=
  if n ≤ r₁ then prefZMod p m n
  else if n ≤ r₂ - 2 then prefZMod p m (n + 2) + δ
  else prefZMod p m (n + 4)

lemma zsDualAdjIdx_lt {m r₁ r₂ k : ℕ} (hm : 5 ≤ m) (hr1 : 1 ≤ r₁)
    (hgap : r₁ + 2 ≤ r₂) (hr2 : r₂ ≤ 2 * m - 2) (hk : k < 2 * m - 4) :
    zsDualAdjIdx r₁ r₂ k < 2 * m := by
  unfold zsDualAdjIdx; split_ifs <;> omega

lemma zsDualAdjIdx_inj {r₁ r₂ k₁ k₂ : ℕ} (hgap : r₁ + 2 ≤ r₂)
    (heq : zsDualAdjIdx r₁ r₂ k₁ = zsDualAdjIdx r₁ r₂ k₂) : k₁ = k₂ := by
  unfold zsDualAdjIdx at heq; split_ifs at heq <;> omega

lemma zsDualAdjIdx_avoids {r₁ r₂ k : ℕ} (hgap : r₁ + 2 ≤ r₂) :
    zsDualAdjIdx r₁ r₂ k ≠ r₁ ∧ zsDualAdjIdx r₁ r₂ k ≠ r₁ + 1 ∧
      zsDualAdjIdx r₁ r₂ k ≠ r₂ ∧ zsDualAdjIdx r₁ r₂ k ≠ r₂ + 1 := by
  unfold zsDualAdjIdx; split_ifs <;> omega

lemma dualAdjPrefZMod_step {p m r₁ r₂ k : ℕ} {δ : ZMod p}
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hr1 : 1 ≤ r₁) (hgap : r₁ + 2 ≤ r₂) (hr2 : r₂ ≤ 2 * m - 2)
    (hpair1 : waleckiZMod p m r₁ + waleckiZMod p m (r₁ + 1) + δ = 0)
    (hpair2 : waleckiZMod p m r₂ + waleckiZMod p m (r₂ + 1) = δ)
    (hk : k < 2 * m - 4) :
    dualAdjPrefZMod p m r₁ r₂ δ k + waleckiZMod p m (zsDualAdjIdx r₁ r₂ k) =
      dualAdjPrefZMod p m r₁ r₂ δ (k + 1) := by
  by_cases hlt1 : k < r₁
  · have hidx : zsDualAdjIdx r₁ r₂ k = k := by unfold zsDualAdjIdx; rw [if_pos hlt1]
    have hcur : dualAdjPrefZMod p m r₁ r₂ δ k = prefZMod p m k := by
      unfold dualAdjPrefZMod; rw [if_pos (by omega)]
    have hnxt : dualAdjPrefZMod p m r₁ r₂ δ (k + 1) = prefZMod p m (k + 1) := by
      unfold dualAdjPrefZMod; rw [if_pos (by omega)]
    rw [hidx, hcur, hnxt]
    exact prefNat_step_zmod hp_eq (by omega) (by omega)
  · by_cases heq1 : k = r₁
    · subst heq1
      have hcur : dualAdjPrefZMod p m k r₂ δ k = prefZMod p m k := by
        unfold dualAdjPrefZMod; rw [if_pos (by omega)]
      have hs_a := prefNat_step_zmod hp_eq (by omega) (by omega : k < 2 * m)
      have hs_b := prefNat_step_zmod hp_eq (by omega) (by omega : k + 1 < 2 * m)
      have hS2 : prefZMod p m k = prefZMod p m (k + 2) + δ := by
        calc
          prefZMod p m k = prefZMod p m k + (waleckiZMod p m k + waleckiZMod p m (k + 1) + δ) := by
            rw [hpair1, add_zero]
          _ = (prefZMod p m k + waleckiZMod p m k) + waleckiZMod p m (k + 1) + δ := by ring
          _ = (prefZMod p m (k + 1) + waleckiZMod p m (k + 1)) + δ := by rw [hs_a]
          _ = prefZMod p m (k + 2) + δ := by rw [hs_b]
      by_cases hadj : k + 2 = r₂
      · subst hadj
        have hidx : zsDualAdjIdx k (k + 2) k = k + 4 := by
          unfold zsDualAdjIdx; rw [if_neg (by omega), if_neg (by omega)]
        have hnxt : dualAdjPrefZMod p m k (k + 2) δ (k + 1) = prefZMod p m (k + 5) := by
          unfold dualAdjPrefZMod
          rw [if_neg (by omega), if_neg (by omega)]
        have hs_c := prefNat_step_zmod hp_eq (by omega) (by omega : k + 2 < 2 * m)
        have hs_d := prefNat_step_zmod hp_eq (by omega) (by omega : k + 3 < 2 * m)
        have hs_e := prefNat_step_zmod hp_eq (by omega) (by omega : k + 4 < 2 * m)
        have hS4 : prefZMod p m (k + 2) + δ = prefZMod p m (k + 4) := by
          calc
            prefZMod p m (k + 2) + δ
                = prefZMod p m (k + 2) + (waleckiZMod p m (k + 2) + waleckiZMod p m (k + 3)) := by
                  have hp2' : waleckiZMod p m (k + 2) + waleckiZMod p m (k + 3) = δ := by
                    simpa [Nat.add_assoc] using hpair2
                  rw [hp2']
            _ = (prefZMod p m (k + 2) + waleckiZMod p m (k + 2)) + waleckiZMod p m (k + 3) := by ring
            _ = prefZMod p m (k + 3) + waleckiZMod p m (k + 3) := by rw [hs_c]
            _ = prefZMod p m (k + 4) := hs_d
        rw [hidx, hcur, hnxt, hS2, hS4, hs_e]
      · have hlt2 : k < r₂ - 2 := by omega
        have hidx : zsDualAdjIdx k r₂ k = k + 2 := by
          unfold zsDualAdjIdx; rw [if_neg (by omega), if_pos hlt2]
        have hnxt : dualAdjPrefZMod p m k r₂ δ (k + 1) = prefZMod p m (k + 3) + δ := by
          unfold dualAdjPrefZMod
          rw [if_neg (by omega), if_pos (by omega)]
        have hs_c := prefNat_step_zmod hp_eq (by omega) (by omega : k + 2 < 2 * m)
        rw [hidx, hcur, hnxt, hS2]
        calc
          (prefZMod p m (k + 2) + δ) + waleckiZMod p m (k + 2)
              = (prefZMod p m (k + 2) + waleckiZMod p m (k + 2)) + δ := by ring
          _ = prefZMod p m (k + 3) + δ := by rw [hs_c]
    · by_cases hlt2 : k + 1 ≤ r₂ - 2
      · have hidx : zsDualAdjIdx r₁ r₂ k = k + 2 := by
          unfold zsDualAdjIdx; rw [if_neg hlt1, if_pos (by omega)]
        have hcur : dualAdjPrefZMod p m r₁ r₂ δ k = prefZMod p m (k + 2) + δ := by
          unfold dualAdjPrefZMod; rw [if_neg (by omega), if_pos (by omega)]
        have hnxt : dualAdjPrefZMod p m r₁ r₂ δ (k + 1) = prefZMod p m (k + 3) + δ := by
          unfold dualAdjPrefZMod; rw [if_neg (by omega), if_pos hlt2]
        have hs_c := prefNat_step_zmod hp_eq (by omega) (by omega : k + 2 < 2 * m)
        rw [hidx, hcur, hnxt]
        calc
          (prefZMod p m (k + 2) + δ) + waleckiZMod p m (k + 2)
              = (prefZMod p m (k + 2) + waleckiZMod p m (k + 2)) + δ := by ring
          _ = prefZMod p m (k + 3) + δ := by rw [hs_c]
      · by_cases heq2 : k = r₂ - 2
        · have hidx : zsDualAdjIdx r₁ r₂ k = r₂ + 2 := by
            unfold zsDualAdjIdx; rw [if_neg hlt1, if_neg (by omega)]; omega
          have hcur : dualAdjPrefZMod p m r₁ r₂ δ k = prefZMod p m r₂ + δ := by
            unfold dualAdjPrefZMod; rw [if_neg (by omega), if_pos (by omega)]
            have hs : k + 2 = r₂ := by omega
            rw [hs]
          have hnxt : dualAdjPrefZMod p m r₁ r₂ δ (k + 1) = prefZMod p m (r₂ + 3) := by
            unfold dualAdjPrefZMod; rw [if_neg (by omega), if_neg hlt2]
            congr 1; omega
          have hs_a := prefNat_step_zmod hp_eq (by omega) (by omega : r₂ < 2 * m)
          have hs_b := prefNat_step_zmod hp_eq (by omega) (by omega : r₂ + 1 < 2 * m)
          have hs_c := prefNat_step_zmod hp_eq (by omega) (by omega : r₂ + 2 < 2 * m)
          rw [hidx, hcur, hnxt]
          calc
            (prefZMod p m r₂ + δ) + waleckiZMod p m (r₂ + 2)
                = (prefZMod p m r₂ + (waleckiZMod p m r₂ + waleckiZMod p m (r₂ + 1))) +
                    waleckiZMod p m (r₂ + 2) := by rw [hpair2]
            _ = ((prefZMod p m r₂ + waleckiZMod p m r₂) + waleckiZMod p m (r₂ + 1)) +
                  waleckiZMod p m (r₂ + 2) := by ring
            _ = (prefZMod p m (r₂ + 1) + waleckiZMod p m (r₂ + 1)) + waleckiZMod p m (r₂ + 2) := by
                  rw [hs_a]
            _ = prefZMod p m (r₂ + 2) + waleckiZMod p m (r₂ + 2) := by rw [hs_b]
            _ = prefZMod p m (r₂ + 3) := hs_c
        · have hidx : zsDualAdjIdx r₁ r₂ k = k + 4 := by
            unfold zsDualAdjIdx; rw [if_neg hlt1, if_neg (by omega)]
          have hcur : dualAdjPrefZMod p m r₁ r₂ δ k = prefZMod p m (k + 4) := by
            unfold dualAdjPrefZMod; rw [if_neg (by omega), if_neg (by omega)]
          have hnxt : dualAdjPrefZMod p m r₁ r₂ δ (k + 1) = prefZMod p m (k + 5) := by
            unfold dualAdjPrefZMod; rw [if_neg (by omega), if_neg hlt2]
          have hs_e := prefNat_step_zmod hp_eq (by omega) (by omega : k + 4 < 2 * m)
          rw [hidx, hcur, hnxt]
          simpa [Nat.add_assoc] using hs_e

lemma dualAdjSeqAux_sum (p m r₁ r₂ : ℕ) (δ : ZMod p) (n k : ℕ)
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hr1 : 1 ≤ r₁) (hgap : r₁ + 2 ≤ r₂) (hr2 : r₂ ≤ 2 * m - 2)
    (hpair1 : waleckiZMod p m r₁ + waleckiZMod p m (r₁ + 1) + δ = 0)
    (hpair2 : waleckiZMod p m r₂ + waleckiZMod p m (r₂ + 1) = δ)
    (hbound : k + n ≤ 2 * m - 4) :
    dualAdjPrefZMod p m r₁ r₂ δ k +
      (waleckiSeqAux (fun j => waleckiZMod p m (zsDualAdjIdx r₁ r₂ j)) n k).sum =
      dualAdjPrefZMod p m r₁ r₂ δ (k + n) := by
  induction n generalizing k with
  | zero => simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    rw [← add_assoc,
      dualAdjPrefZMod_step hp_eq hm hr1 hgap hr2 hpair1 hpair2 (by omega),
      ih (k + 1) (by omega)]
    congr 1; omega

lemma prefZMod_ne_shift_of_pm1 {p m x y : ℕ} {δ : ZMod p}
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hy1 : 1 ≤ y) (hy2 : y ≤ 2 * m)
    (hfar : x + 3 ≤ y ∨ y + 3 ≤ x) (hδ : δ = 1 ∨ δ = -1) :
    prefZMod p m x ≠ prefZMod p m y + δ := by
  rcases hδ with rfl | rfl
  · exact prefZMod_ne_add_one_of_far hp_eq hm hx1 hx2 hy1 hy2 hfar
  · intro heq
    have heq' : prefZMod p m y = prefZMod p m x + 1 := by
      calc
        prefZMod p m y = (prefZMod p m y + (-1 : ZMod p)) + 1 := by ring
        _ = prefZMod p m x + 1 := by rw [← heq]
    have hfar' : y + 3 ≤ x ∨ x + 3 ≤ y := by
      rcases hfar with h | h
      · exact Or.inr h
      · exact Or.inl h
    exact prefZMod_ne_add_one_of_far hp_eq hm hy1 hy2 hx1 hx2 hfar' heq'

lemma dualAdjPrefZMod_ne_of_lt {p m r₁ r₂ n₁ n₂ : ℕ} {δ : ZMod p}
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hr1 : 1 ≤ r₁) (hgap : r₁ + 2 ≤ r₂) (hr2 : r₂ ≤ 2 * m - 2)
    (hδ : δ = 1 ∨ δ = -1)
    (h1a : 1 ≤ n₁) (hlt : n₁ < n₂) (h2b : n₂ ≤ 2 * m - 4) :
    dualAdjPrefZMod p m r₁ r₂ δ n₁ ≠ dualAdjPrefZMod p m r₁ r₂ δ n₂ := by
  intro heq
  by_cases h1_seg0 : n₁ ≤ r₁
  · have hv1 : dualAdjPrefZMod p m r₁ r₂ δ n₁ = prefZMod p m n₁ := by
      unfold dualAdjPrefZMod; rw [if_pos h1_seg0]
    by_cases h2_seg0 : n₂ ≤ r₁
    · have hv2 : dualAdjPrefZMod p m r₁ r₂ δ n₂ = prefZMod p m n₂ := by
        unfold dualAdjPrefZMod; rw [if_pos h2_seg0]
      rw [hv1, hv2] at heq
      have := prefZMod_inj hp_eq (by omega) h1a (by omega) (by omega) (by omega) heq
      omega
    · by_cases h2_seg1 : n₂ ≤ r₂ - 2
      · have hv2 : dualAdjPrefZMod p m r₁ r₂ δ n₂ = prefZMod p m (n₂ + 2) + δ := by
          unfold dualAdjPrefZMod; rw [if_neg h2_seg0, if_pos h2_seg1]
        rw [hv1, hv2] at heq
        exact prefZMod_ne_shift_of_pm1 hp_eq hm h1a (by omega) (by omega) (by omega)
          (Or.inl (by omega)) hδ heq
      · have hv2 : dualAdjPrefZMod p m r₁ r₂ δ n₂ = prefZMod p m (n₂ + 4) := by
          unfold dualAdjPrefZMod; rw [if_neg h2_seg0, if_neg h2_seg1]
        rw [hv1, hv2] at heq
        have := prefZMod_inj hp_eq (by omega) h1a (by omega) (by omega) (by omega) heq
        omega
  · by_cases h1_seg1 : n₁ ≤ r₂ - 2
    · have hv1 : dualAdjPrefZMod p m r₁ r₂ δ n₁ = prefZMod p m (n₁ + 2) + δ := by
        unfold dualAdjPrefZMod; rw [if_neg h1_seg0, if_pos h1_seg1]
      have h2_not0 : ¬ n₂ ≤ r₁ := by omega
      by_cases h2_seg1 : n₂ ≤ r₂ - 2
      · have hv2 : dualAdjPrefZMod p m r₁ r₂ δ n₂ = prefZMod p m (n₂ + 2) + δ := by
          unfold dualAdjPrefZMod; rw [if_neg h2_not0, if_pos h2_seg1]
        rw [hv1, hv2] at heq
        have hpz : prefZMod p m (n₁ + 2) = prefZMod p m (n₂ + 2) := add_right_cancel heq
        have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hpz
        omega
      · have hv2 : dualAdjPrefZMod p m r₁ r₂ δ n₂ = prefZMod p m (n₂ + 4) := by
          unfold dualAdjPrefZMod; rw [if_neg h2_not0, if_neg h2_seg1]
        rw [hv1, hv2] at heq
        exact prefZMod_ne_shift_of_pm1 hp_eq hm (by omega) (by omega) (by omega) (by omega)
          (Or.inr (by omega)) hδ heq.symm
    · have hv1 : dualAdjPrefZMod p m r₁ r₂ δ n₁ = prefZMod p m (n₁ + 4) := by
        unfold dualAdjPrefZMod; rw [if_neg h1_seg0, if_neg h1_seg1]
      have hv2 : dualAdjPrefZMod p m r₁ r₂ δ n₂ = prefZMod p m (n₂ + 4) := by
        unfold dualAdjPrefZMod; rw [if_neg (by omega), if_neg (by omega)]
      rw [hv1, hv2] at heq
      have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) heq
      omega

lemma dualAdjBuild_valid (p m r₁ r₂ : ℕ) (δ : ZMod p)
    (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (hr1 : 1 ≤ r₁) (hgap : r₁ + 2 ≤ r₂) (hr2 : r₂ ≤ 2 * m - 2)
    (hδ : δ = 1 ∨ δ = -1)
    (hpair1 : waleckiZMod p m r₁ + waleckiZMod p m (r₁ + 1) + δ = 0)
    (hpair2 : waleckiZMod p m r₂ + waleckiZMod p m (r₂ + 1) = δ)
    (w₁ w₂ w₃ w₄ : ZMod p)
    (hw1 : w₁ ≠ 0) (hw2 : w₂ ≠ 0) (hw3 : w₃ ≠ 0) (hw4 : w₄ ≠ 0)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hmatch1 : (waleckiZMod p m r₁ = w₁ ∧ waleckiZMod p m (r₁ + 1) = w₂) ∨
      (waleckiZMod p m r₁ = w₂ ∧ waleckiZMod p m (r₁ + 1) = w₁))
    (hmatch2 : (waleckiZMod p m r₂ = w₃ ∧ waleckiZMod p m (r₂ + 1) = w₄) ∨
      (waleckiZMod p m r₂ = w₄ ∧ waleckiZMod p m (r₂ + 1) = w₃))
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ z, z ∈ C₀ ↔ z ≠ 0 ∧ z ≠ w₁ ∧ z ≠ w₂ ∧ z ≠ w₃ ∧ z ≠ w₄) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let f : ℕ → ZMod p := fun k => waleckiZMod p m (zsDualAdjIdx r₁ r₂ k)
  let l₀ := waleckiSeqAux f (2 * m - 4) 0
  have hnodup : l₀.Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    exact zsDualAdjIdx_inj hgap
      (waleckiZMod_inj hp_eq (by omega)
        (zsDualAdjIdx_lt hm hr1 hgap hr2 (by omega))
        (zsDualAdjIdx_lt hm hr1 hgap hr2 (by omega)) hab)
  have hlen : l₀.length = 2 * m - 4 := waleckiSeqAux_length f (2 * m - 4) 0
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro z hz
    rw [List.mem_toFinset] at hz
    obtain ⟨k, hk, rfl⟩ := (waleckiSeqAux_mem f (2 * m - 4) 0 z).mp hz
    simp only [zero_add] at *
    have hlt := zsDualAdjIdx_lt hm hr1 hgap hr2 hk
    obtain ⟨hav1, hav2, hav3, hav4⟩ := zsDualAdjIdx_avoids (k := k) hgap
    rw [hC₀]
    refine ⟨waleckiZMod_ne_zero hp_eq (by omega) hlt, ?_, ?_, ?_, ?_⟩
    · intro h
      rcases hmatch1 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hav1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
      · exact hav2 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
    · intro h
      rcases hmatch1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hav2 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
      · exact hav1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
    · intro h
      rcases hmatch2 with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact hav3 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
      · exact hav4 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
    · intro h
      rcases hmatch2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hav4 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
      · exact hav3 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)
  have hCardC : C₀.card = 2 * m - 4 := by
    rw [card_complement_five p hp w₁ w₂ w₃ w₄ hw1 hw2 hw3 hw4 h12 h13 h14 h23 h24 h34 C₀ hC₀]
    omega
  have hCardL : l₀.toFinset.card = 2 * m - 4 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ := Finset.eq_of_subset_of_card_le hSub (by omega)
  refine ⟨l₀, hnodup, hEq, ?_⟩
  intro n₁ hn₁ n₂ hn₂ hsum
  rw [hlen] at hn₁ hn₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
  have hp0 : dualAdjPrefZMod p m r₁ r₂ δ 0 = 0 := by
    unfold dualAdjPrefZMod; rw [if_pos (by omega)]; exact prefZMod_zero p m
  have hs1 : (l₀.take n₁).sum = dualAdjPrefZMod p m r₁ r₂ δ n₁ := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take f (2 * m - 4) n₁ 0 h1b]
    have h := dualAdjSeqAux_sum p m r₁ r₂ δ n₁ 0 hp_eq hm hr1 hgap hr2 hpair1 hpair2 (by omega)
    simpa [hp0] using h
  have hs2 : (l₀.take n₂).sum = dualAdjPrefZMod p m r₁ r₂ δ n₂ := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take f (2 * m - 4) n₂ 0 h2b]
    have h := dualAdjSeqAux_sum p m r₁ r₂ δ n₂ 0 hp_eq hm hr1 hgap hr2 hpair1 hpair2 (by omega)
    simpa [hp0] using h
  rw [hs1, hs2] at hsum
  by_cases hlt1 : n₁ < n₂
  · exact False.elim (dualAdjPrefZMod_ne_of_lt hp_eq hm hr1 hgap hr2 hδ h1a hlt1 h2b hsum)
  · by_cases hlt2 : n₂ < n₁
    · exact False.elim (dualAdjPrefZMod_ne_of_lt hp_eq hm hr1 hgap hr2 hδ h2a hlt2 h1b hsum.symm)
    · omega

lemma pick_two_non_antipodal {p : ℕ} (u v w : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (hw1 : w ≠ 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsum : 1 + u + v + w = 0) :
    ∃ a b c : ZMod p,
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      1 + a + b + c = 0 ∧
      1 + a ≠ 0 ∧ 1 + b ≠ 0 ∧
      (∀ q : ZMod p, (q = u ∨ q = v ∨ q = w) ↔ (q = a ∨ q = b ∨ q = c)) := by
  by_cases hu_anti : 1 + u = 0
  · have hv_na : 1 + v ≠ 0 := by
      intro h; apply huv
      calc u = (1 + u) - 1 := by ring
        _ = (1 + v) - 1 := by rw [hu_anti, h]
        _ = v := by ring
    have hw_na : 1 + w ≠ 0 := by
      intro h; apply huw
      calc u = (1 + u) - 1 := by ring
        _ = (1 + w) - 1 := by rw [hu_anti, h]
        _ = w := by ring
    refine ⟨v, w, u, hv0, hw0, hu0, hv1, hw1, hu1, hvw, huv.symm, huw.symm,
      by linear_combination hsum, hv_na, hw_na, ?_⟩
    intro q
    exact ⟨fun h => by rcases h with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h),
      fun h => by rcases h with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h⟩
  · by_cases hv_anti : 1 + v = 0
    · have hw_na : 1 + w ≠ 0 := by
        intro h; apply hvw
        calc v = (1 + v) - 1 := by ring
          _ = (1 + w) - 1 := by rw [hv_anti, h]
          _ = w := by ring
      refine ⟨u, w, v, hu0, hw0, hv0, hu1, hw1, hv1, huw, huv, hvw.symm,
        by linear_combination hsum, hu_anti, hw_na, ?_⟩
      intro q
      exact ⟨fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
        fun h => by rcases h with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
    · refine ⟨u, v, w, hu0, hv0, hw0, hu1, hv1, hw1, huv, huw, hvw,
        hsum, hu_anti, hv_anti, ?_⟩
      intro q; exact Iff.rfl

lemma exists_good_stride {p m : ℕ} [Fact p.Prime] (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (u v w : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (hw1 : w ≠ 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsum : 1 + u + v + w = 0) :
    ∃ x y z t d : ZMod p,
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ t ≠ 0 ∧
      x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t ∧
      d ≠ 0 ∧ x + y + d = 0 ∧ z + t = d ∧
      d * waleckiZMod p m 0 ≠ x ∧ d * waleckiZMod p m 0 ≠ y ∧
      d * waleckiZMod p m 0 ≠ z ∧ d * waleckiZMod p m 0 ≠ t ∧
      (∀ q : ZMod p, (q = 1 ∨ q = u ∨ q = v ∨ q = w) ↔ (q = x ∨ q = y ∨ q = z ∨ q = t)) := by
  obtain ⟨a, b, c, ha0, hb0, hc0, ha1, hb1, hc1, hab, hac, hbc, habc_sum, ha_na, hb_na, hset3⟩ :=
    pick_two_non_antipodal u v w hu0 hv0 hw0 hu1 hv1 hw1 huv huw hvw hsum
  let mZ : ZMod p := waleckiZMod p m 0
  have hmZ : 2 * mZ + 1 = 0 := waleckiZMod_zero_two_mul_add_one hp_eq
  have h2_cast : (2 : ZMod p) ≠ 0 := by
    simpa using (natCast_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega))
  have h3_cast : (3 : ZMod p) ≠ 0 := by
    simpa using (natCast_ne_zero_of_lt (p := p) (k := 3) (by omega) (by omega))
  have h6_cast : (6 : ZMod p) ≠ 0 := by
    simpa using (natCast_ne_zero_of_lt (p := p) (k := 6) (by omega) (by omega))
  have h10_cast : (10 : ZMod p) ≠ 0 := by
    simpa using (natCast_ne_zero_of_lt (p := p) (k := 10) (by omega) (by omega))
  let d₁ : ZMod p := -(1 + a)
  have hd1_0 : d₁ ≠ 0 := fun h => ha_na (neg_eq_zero.mp h)
  have hd1_ne1 : d₁ * mZ ≠ 1 := by
    intro h; apply ha1; dsimp only [d₁] at h
    linear_combination ((1 + a : ZMod p) * hmZ) + 2 * h
  have hd1_nea : d₁ * mZ ≠ a := by
    intro h; apply ha1; dsimp only [d₁] at h
    linear_combination -((1 + a : ZMod p) * hmZ) - 2 * h
  by_cases hd1_b : d₁ * mZ = b
  · let d₂ : ZMod p := 1 + a
    have hd2_0 : d₂ ≠ 0 := ha_na
    have hbc_eq : b + c + d₂ = 0 := by dsimp only [d₂]; linear_combination habc_sum
    have hd2_neb : d₂ * mZ ≠ b := by
      intro h; apply hbc; dsimp only [d₂] at h hbc_eq
      linear_combination ((1 + a : ZMod p) * hmZ) - 2 * h - hbc_eq
    have hd2_nec : d₂ * mZ ≠ c := by
      intro h; apply hbc; dsimp only [d₂] at h hbc_eq
      linear_combination 2 * h + hbc_eq - ((1 + a : ZMod p) * hmZ)
    by_cases hd2_1 : d₂ * mZ = 1
    · exfalso; apply hb_na
      have h2b : 1 + a = 2 * b := by
        dsimp only [d₁] at hd1_b; linear_combination ((1 + a : ZMod p) * hmZ) + 2 * hd1_b
      have ha_neg3 : 1 + a + 2 = 0 := by
        dsimp only [d₂] at hd2_1; linear_combination ((1 + a : ZMod p) * hmZ) - 2 * hd2_1
      apply mul_left_cancel₀ h2_cast
      linear_combination ha_neg3 - h2b
    · by_cases hd2_a : d₂ * mZ = a
      · have h2b : 1 + a = 2 * b := by
          dsimp only [d₁] at hd1_b; linear_combination ((1 + a : ZMod p) * hmZ) + 2 * hd1_b
        have h3a : 3 * a + 1 = 0 := by
          dsimp only [d₂] at hd2_a; linear_combination ((1 + a : ZMod p) * hmZ) - 2 * hd2_a
        have h3b : 3 * b - 1 = 0 := by
          apply mul_left_cancel₀ h2_cast
          linear_combination h3a - 3 * h2b
        have hc_neg1 : c + 1 = 0 := by
          apply mul_left_cancel₀ h3_cast
          linear_combination 3 * habc_sum - h3a - h3b
        let d₃ : ZMod p := -(1 + b)
        have hd3_0 : d₃ ≠ 0 := fun h => hb_na (neg_eq_zero.mp h)
        have hd3_ne1 : d₃ * mZ ≠ 1 := by
          intro h; apply hb1; dsimp only [d₃] at h
          linear_combination ((1 + b : ZMod p) * hmZ) + 2 * h
        have hd3_neb : d₃ * mZ ≠ b := by
          intro h; apply hb1; dsimp only [d₃] at h
          linear_combination -((1 + b : ZMod p) * hmZ) - 2 * h
        have hd3_nea : d₃ * mZ ≠ a := by
          intro h; apply h6_cast; dsimp only [d₃] at h
          linear_combination 3 * ((1 + b : ZMod p) * hmZ) + 6 * h - h3b + 2 * h3a
        have hd3_nec : d₃ * mZ ≠ c := by
          intro h; apply h10_cast; dsimp only [d₃] at h
          linear_combination 3 * ((1 + b : ZMod p) * hmZ) + 6 * h - h3b + 6 * hc_neg1
        refine ⟨1, b, a, c, d₃, one_ne_zero, hb0, ha0, hc0,
          hb1.symm, ha1.symm, hc1.symm, hab.symm, hbc, hac, hd3_0,
          by dsimp only [d₃]; ring,
          by dsimp only [d₃]; linear_combination habc_sum,
          hd3_ne1, hd3_neb, hd3_nea, hd3_nec, ?_⟩
        intro q
        constructor
        · intro h
          rcases h with h1 | hrest
          · exact Or.inl h1
          · rcases (hset3 q).mp hrest with ha | hb | hc
            · exact Or.inr (Or.inr (Or.inl ha))
            · exact Or.inr (Or.inl hb)
            · exact Or.inr (Or.inr (Or.inr hc))
        · intro h
          rcases h with h1 | hb | ha | hc
          · exact Or.inl h1
          · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inl hb)))
          · exact Or.inr ((hset3 q).mpr (Or.inl ha))
          · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inr hc)))
      · refine ⟨b, c, 1, a, d₂, hb0, hc0, one_ne_zero, ha0,
          hbc, hb1, hab.symm, hc1, hac.symm, ha1.symm, hd2_0,
          hbc_eq, rfl,
          hd2_neb, hd2_nec, hd2_1, hd2_a, ?_⟩
        intro q
        constructor
        · intro h
          rcases h with h1 | hrest
          · exact Or.inr (Or.inr (Or.inl h1))
          · rcases (hset3 q).mp hrest with ha | hb | hc
            · exact Or.inr (Or.inr (Or.inr ha))
            · exact Or.inl hb
            · exact Or.inr (Or.inl hc)
        · intro h
          rcases h with hb | hc | h1 | ha
          · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inl hb)))
          · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inr hc)))
          · exact Or.inl h1
          · exact Or.inr ((hset3 q).mpr (Or.inl ha))
  · by_cases hd1_c : d₁ * mZ = c
    · let d₂ : ZMod p := 1 + a
      have hd2_0 : d₂ ≠ 0 := ha_na
      have hbc_eq : b + c + d₂ = 0 := by dsimp only [d₂]; linear_combination habc_sum
      have hd2_neb : d₂ * mZ ≠ b := by
        intro h; apply hbc; dsimp only [d₂] at h hbc_eq
        linear_combination ((1 + a : ZMod p) * hmZ) - 2 * h - hbc_eq
      have hd2_nec : d₂ * mZ ≠ c := by
        intro h; apply hbc; dsimp only [d₂] at h hbc_eq
        linear_combination 2 * h + hbc_eq - ((1 + a : ZMod p) * hmZ)
      by_cases hd2_1 : d₂ * mZ = 1
      · have h2c : 1 + a = 2 * c := by
          dsimp only [d₁] at hd1_c; linear_combination ((1 + a : ZMod p) * hmZ) + 2 * hd1_c
        have ha_neg3 : 1 + a + 2 = 0 := by
          dsimp only [d₂] at hd2_1; linear_combination ((1 + a : ZMod p) * hmZ) - 2 * hd2_1
        have hc_neg1 : c + 1 = 0 := by
          apply mul_left_cancel₀ h2_cast
          linear_combination ha_neg3 - h2c
        have hb_pos3 : b = 3 := by
          linear_combination habc_sum - ha_neg3 - hc_neg1
        let d₃ : ZMod p := -(1 + b)
        have hd3_0 : d₃ ≠ 0 := fun h => hb_na (neg_eq_zero.mp h)
        have hd3_ne1 : d₃ * mZ ≠ 1 := by
          intro h; apply hb1; dsimp only [d₃] at h
          linear_combination ((1 + b : ZMod p) * hmZ) + 2 * h
        have hd3_neb : d₃ * mZ ≠ b := by
          intro h; apply hb1; dsimp only [d₃] at h
          linear_combination -((1 + b : ZMod p) * hmZ) - 2 * h
        have hd3_nea : d₃ * mZ ≠ a := by
          intro h; apply h10_cast; dsimp only [d₃] at h
          linear_combination ((1 + b : ZMod p) * hmZ) + 2 * h - hb_pos3 + 2 * ha_neg3
        have hd3_nec : d₃ * mZ ≠ c := by
          intro h; apply h6_cast; dsimp only [d₃] at h
          linear_combination ((1 + b : ZMod p) * hmZ) + 2 * h - hb_pos3 + 2 * hc_neg1
        refine ⟨1, b, a, c, d₃, one_ne_zero, hb0, ha0, hc0,
          hb1.symm, ha1.symm, hc1.symm, hab.symm, hbc, hac, hd3_0,
          by dsimp only [d₃]; ring,
          by dsimp only [d₃]; linear_combination habc_sum,
          hd3_ne1, hd3_neb, hd3_nea, hd3_nec, ?_⟩
        intro q
        constructor
        · intro h
          rcases h with h1 | hrest
          · exact Or.inl h1
          · rcases (hset3 q).mp hrest with ha | hb | hc
            · exact Or.inr (Or.inr (Or.inl ha))
            · exact Or.inr (Or.inl hb)
            · exact Or.inr (Or.inr (Or.inr hc))
        · intro h
          rcases h with h1 | hb | ha | hc
          · exact Or.inl h1
          · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inl hb)))
          · exact Or.inr ((hset3 q).mpr (Or.inl ha))
          · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inr hc)))
      · by_cases hd2_a : d₂ * mZ = a
        · exfalso; apply hb_na
          have h2c : 1 + a = 2 * c := by
            dsimp only [d₁] at hd1_c; linear_combination ((1 + a : ZMod p) * hmZ) + 2 * hd1_c
          have h3a : 3 * a + 1 = 0 := by
            dsimp only [d₂] at hd2_a; linear_combination ((1 + a : ZMod p) * hmZ) - 2 * hd2_a
          have h3c : 3 * c - 1 = 0 := by
            apply mul_left_cancel₀ h2_cast
            linear_combination h3a - 3 * h2c
          apply mul_left_cancel₀ h3_cast
          linear_combination 3 * habc_sum - h3a - h3c
        · refine ⟨b, c, 1, a, d₂, hb0, hc0, one_ne_zero, ha0,
            hbc, hb1, hab.symm, hc1, hac.symm, ha1.symm, hd2_0,
            hbc_eq, rfl,
            hd2_neb, hd2_nec, hd2_1, hd2_a, ?_⟩
          intro q
          constructor
          · intro h
            rcases h with h1 | hrest
            · exact Or.inr (Or.inr (Or.inl h1))
            · rcases (hset3 q).mp hrest with ha | hb | hc
              · exact Or.inr (Or.inr (Or.inr ha))
              · exact Or.inl hb
              · exact Or.inr (Or.inl hc)
          · intro h
            rcases h with hb | hc | h1 | ha
            · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inl hb)))
            · exact Or.inr ((hset3 q).mpr (Or.inr (Or.inr hc)))
            · exact Or.inl h1
            · exact Or.inr ((hset3 q).mpr (Or.inl ha))
    · refine ⟨1, a, b, c, d₁, one_ne_zero, ha0, hb0, hc0,
        ha1.symm, hb1.symm, hc1.symm, hab, hac, hbc, hd1_0,
        by dsimp only [d₁]; ring,
        by dsimp only [d₁]; linear_combination habc_sum,
        hd1_ne1, hd1_nea, hd1_b, hd1_c, ?_⟩
      intro q
      constructor
      · intro h
        rcases h with h1 | hrest
        · exact Or.inl h1
        · exact Or.inr ((hset3 q).mp hrest)
      · intro h
        rcases h with h1 | hrest
        · exact Or.inl h1
        · exact Or.inr ((hset3 q).mpr hrest)

lemma odd_prime_normalized_t5_zerosum (p m : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (u v w : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (hw1 : w ≠ 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hsum : 1 + u + v + w = 0)
    (C : Finset (ZMod p))
    (hC : ∀ q, q ∈ C ↔ q ≠ 0 ∧ q ≠ 1 ∧ q ≠ u ∧ q ≠ v ∧ q ≠ w) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨x, y, z, t, d, hx0, hy0, hz0, ht0,
      hxy, hxz, hxt, hyz, hyt, hzt, hd0, hxyd, hztd,
      hdm_x, hdm_y, hdm_z, hdm_t, hset4⟩ :=
    exists_good_stride hp_eq hm u v w hu0 hv0 hw0 hu1 hv1 hw1 huv huw hvw hsum
  let wx : ZMod p := x / d
  let wy : ZMod p := y / d
  let wz : ZMod p := z / d
  let wt : ZMod p := t / d
  have hdx : d * wx = x := mul_div_cancel₀ x hd0
  have hdy : d * wy = y := mul_div_cancel₀ y hd0
  have hdz : d * wz = z := mul_div_cancel₀ z hd0
  have hdt : d * wt = t := mul_div_cancel₀ t hd0
  have hwx0 : wx ≠ 0 := div_ne_zero hx0 hd0
  have hwy0 : wy ≠ 0 := div_ne_zero hy0 hd0
  have hwz0 : wz ≠ 0 := div_ne_zero hz0 hd0
  have hwt0 : wt ≠ 0 := div_ne_zero ht0 hd0
  have hne_div {q₁ q₂ : ZMod p} (hq : q₁ ≠ q₂) : q₁ / d ≠ q₂ / d := by
    intro h; apply hq
    calc q₁ = d * (q₁ / d) := (mul_div_cancel₀ q₁ hd0).symm
      _ = d * (q₂ / d) := by rw [h]
      _ = q₂ := mul_div_cancel₀ q₂ hd0
  have hwxy : wx ≠ wy := hne_div hxy
  have hwxz : wx ≠ wz := hne_div hxz
  have hwxt : wx ≠ wt := hne_div hxt
  have hwyz : wy ≠ wz := hne_div hyz
  have hwyt : wy ≠ wt := hne_div hyt
  have hwzt : wz ≠ wt := hne_div hzt
  have hsum_neg1 : 1 + wx + wy = 0 := by
    apply mul_left_cancel₀ hd0
    calc d * (1 + wx + wy) = d + d * wx + d * wy := by ring
      _ = d + x + y := by rw [hdx, hdy]
      _ = 0 := by linear_combination hxyd
      _ = d * 0 := (mul_zero d).symm
  have hsum_pos1 : wz + wt = 1 := by
    apply mul_left_cancel₀ hd0
    calc d * (wz + wt) = d * wz + d * wt := by ring
      _ = z + t := by rw [hdz, hdt]
      _ = d * 1 := by rw [hztd, mul_one]
  have hwx_ne_neg1 : wx + 1 ≠ 0 := by
    intro h; apply hy0
    have hxd : x + d = 0 := by
      calc x + d = d * wx + d := by rw [hdx]
        _ = d * (wx + 1) := by ring
        _ = 0 := by rw [h, mul_zero]
    linear_combination hxyd - hxd
  have hwy_ne_neg1 : wy + 1 ≠ 0 := by
    intro h; apply hx0
    have hyd : y + d = 0 := by
      calc y + d = d * wy + d := by rw [hdy]
        _ = d * (wy + 1) := by ring
        _ = 0 := by rw [h, mul_zero]
    linear_combination hxyd - hyd
  have hwz_ne_pos1 : wz ≠ 1 := by
    intro h; apply ht0
    have hzd : z = d := by rw [← hdz, h, mul_one]
    linear_combination hztd - hzd
  have hwt_ne_pos1 : wt ≠ 1 := by
    intro h; apply hz0
    have htd : t = d := by rw [← hdt, h, mul_one]
    linear_combination hztd - htd
  have hU := waleckiList_toFinset hp_eq (by omega)
  have memL {q : ZMod p} (hq0 : q ≠ 0) : q ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]; exact Finset.mem_erase.mpr ⟨hq0, Finset.mem_univ _⟩
  obtain ⟨ix, hix_lt, hix_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 wx).mp (memL hwx0)
  obtain ⟨iy, hiy_lt, hiy_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 wy).mp (memL hwy0)
  obtain ⟨iz, hiz_lt, hiz_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 wz).mp (memL hwz0)
  obtain ⟨it, hit_lt, hit_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 wt).mp (memL hwt0)
  simp only [zero_add] at hix_eq hiy_eq hiz_eq hit_eq
  have hix_ne_iy : ix ≠ iy := fun h => hwxy (by rw [← hix_eq, ← hiy_eq, h])
  have hiz_ne_it : iz ≠ it := fun h => hwzt (by rw [← hiz_eq, ← hit_eq, h])
  have hix_ne_iz : ix ≠ iz := fun h => hwxz (by rw [← hix_eq, ← hiz_eq, h])
  have hiz_ne0 : iz ≠ 0 := by
    intro h; apply hdm_z; rw [← hdz, ← hiz_eq, h]
  have hit_ne0 : it ≠ 0 := by
    intro h; apply hdm_t; rw [← hdt, ← hit_eq, h]
  have hix_ne_last : ix ≠ 2 * m - 1 := by
    intro h; apply hwx_ne_neg1; rw [← hix_eq, h]; exact waleckiZMod_last_add_one hp_eq (by omega)
  have hiy_ne_last : iy ≠ 2 * m - 1 := by
    intro h; apply hwy_ne_neg1; rw [← hiy_eq, h]; exact waleckiZMod_last_add_one hp_eq (by omega)
  have hiz_ne1 : iz ≠ 1 := by
    intro h; apply hwz_ne_pos1; rw [← hiz_eq, h]; exact waleckiZMod_one (by omega)
  have hit_ne1 : it ≠ 1 := by
    intro h; apply hwt_ne_pos1; rw [← hit_eq, h]; exact waleckiZMod_one (by omega)
  obtain ⟨hex1, hex2⟩ := elemNat_bounds (by omega) hix_lt
  obtain ⟨hey1, hey2⟩ := elemNat_bounds (by omega) hiy_lt
  obtain ⟨hez1, hez2⟩ := elemNat_bounds (by omega) hiz_lt
  obtain ⟨het1, het2⟩ := elemNat_bounds (by omega) hit_lt
  have hex_ne2m : elemNat m ix ≠ 2 * m := fun h =>
    hix_ne_last (elemNat_inj (by omega) hix_lt (by omega) (h.trans (elemNat_last (by omega)).symm))
  have hey_ne2m : elemNat m iy ≠ 2 * m := fun h =>
    hiy_ne_last (elemNat_inj (by omega) hiy_lt (by omega) (h.trans (elemNat_last (by omega)).symm))
  have hez_ne1 : elemNat m iz ≠ 1 := fun h =>
    hiz_ne1 (elemNat_inj (by omega) hiz_lt (by omega) (h.trans (elemNat_one (by omega)).symm))
  have het_ne1 : elemNat m it ≠ 1 := fun h =>
    hit_ne1 (elemNat_inj (by omega) hit_lt (by omega) (h.trans (elemNat_one (by omega)).symm))
  have hnat_neg1 : elemNat m ix + elemNat m iy = 2 * m := by
    apply neg_one_pair_nat_sum hp_eq hm (by omega) (by omega) (by omega) (by omega)
    have hs := hsum_neg1; rw [← hix_eq, ← hiy_eq] at hs; exact hs
  have hnat_pos1 : elemNat m iz + elemNat m it = 2 * m + 2 := by
    apply pos_one_pair_nat_sum hp_eq hm (by omega) (by omega) (by omega) (by omega)
    have hs := hsum_pos1; rw [← hiz_eq, ← hit_eq] at hs; exact hs
  have hex_ip :
      ∃ ip : ℕ, 1 ≤ ip ∧ ip ≤ 2 * m - 3 ∧
        waleckiZMod p m ip + waleckiZMod p m (ip + 1) + 1 = 0 ∧
        ((waleckiZMod p m ip = wx ∧ waleckiZMod p m (ip + 1) = wy) ∨
         (waleckiZMod p m ip = wy ∧ waleckiZMod p m (ip + 1) = wx)) := by
    by_cases hlt : ix < iy
    · obtain ⟨ha, hb, hc⟩ := zs_elemNat_adj_of_sum_two_mul_any hm hlt hiy_lt hnat_neg1
      subst hc
      refine ⟨ix, ha, hb, ?_, Or.inl ⟨hix_eq, hiy_eq⟩⟩
      rw [hix_eq, hiy_eq]; linear_combination hsum_neg1
    · have hlt' : iy < ix := by omega
      have hnat' : elemNat m iy + elemNat m ix = 2 * m := by omega
      obtain ⟨ha, hb, hc⟩ := zs_elemNat_adj_of_sum_two_mul_any hm hlt' hix_lt hnat'
      subst hc
      refine ⟨iy, ha, hb, ?_, Or.inr ⟨hiy_eq, hix_eq⟩⟩
      rw [hiy_eq, hix_eq]; linear_combination hsum_neg1
  have hex_iq :
      ∃ iq : ℕ, 2 ≤ iq ∧ iq ≤ 2 * m - 2 ∧
        waleckiZMod p m iq + waleckiZMod p m (iq + 1) = 1 ∧
        ((waleckiZMod p m iq = wz ∧ waleckiZMod p m (iq + 1) = wt) ∨
         (waleckiZMod p m iq = wt ∧ waleckiZMod p m (iq + 1) = wz)) := by
    by_cases hlt : iz < it
    · obtain ⟨ha, hb, hc⟩ := elemNat_adj_of_sum_two_mul_add_two hm (by omega) hlt hit_lt hnat_pos1
      subst hc
      refine ⟨iz, ha, hb, ?_, Or.inl ⟨hiz_eq, hit_eq⟩⟩
      rw [hiz_eq, hit_eq]; exact hsum_pos1
    · have hlt' : it < iz := by omega
      have hnat' : elemNat m it + elemNat m iz = 2 * m + 2 := by omega
      obtain ⟨ha, hb, hc⟩ := elemNat_adj_of_sum_two_mul_add_two hm (by omega) hlt' hiz_lt hnat'
      subst hc
      refine ⟨it, ha, hb, ?_, Or.inr ⟨hit_eq, hiz_eq⟩⟩
      rw [hit_eq, hiz_eq]; linear_combination hsum_pos1
  obtain ⟨ip, hip1, hip2, hpair_ip, hmatch_ip⟩ := hex_ip
  obtain ⟨iq, hiq1, hiq2, hpair_iq, hmatch_iq⟩ := hex_iq
  have hip_disj : ip + 2 ≤ iq ∨ iq + 2 ≤ ip := by
    have hne00 : ip ≠ iq := by
      intro h; subst h
      rcases hmatch_ip with ⟨hx_eq, _⟩ | ⟨hy_eq, _⟩ <;>
        rcases hmatch_iq with ⟨hz_eq, _⟩ | ⟨ht_eq, _⟩
      · exact hwxz (hx_eq.symm.trans hz_eq)
      · exact hwxt (hx_eq.symm.trans ht_eq)
      · exact hwyz (hy_eq.symm.trans hz_eq)
      · exact hwyt (hy_eq.symm.trans ht_eq)
    have hne01 : ip + 1 ≠ iq := by
      intro h
      rcases hmatch_ip with ⟨_, hy_eq⟩ | ⟨_, hx_eq⟩ <;>
        rcases hmatch_iq with ⟨hz_eq, _⟩ | ⟨ht_eq, _⟩
      · rw [h] at hy_eq; exact hwyz (hy_eq.symm.trans hz_eq)
      · rw [h] at hy_eq; exact hwyt (hy_eq.symm.trans ht_eq)
      · rw [h] at hx_eq; exact hwxz (hx_eq.symm.trans hz_eq)
      · rw [h] at hx_eq; exact hwxt (hx_eq.symm.trans ht_eq)
    have hne10 : iq + 1 ≠ ip := by
      intro h
      rcases hmatch_iq with ⟨_, ht_eq⟩ | ⟨_, hz_eq⟩ <;>
        rcases hmatch_ip with ⟨hx_eq, _⟩ | ⟨hy_eq, _⟩
      · rw [h] at ht_eq; exact hwxt (hx_eq.symm.trans ht_eq)
      · rw [h] at ht_eq; exact hwyt (hy_eq.symm.trans ht_eq)
      · rw [h] at hz_eq; exact hwxz (hx_eq.symm.trans hz_eq)
      · rw [h] at hz_eq; exact hwyz (hy_eq.symm.trans hz_eq)
    omega
  let C₀ : Finset (ZMod p) := Finset.univ.filter (fun q => d * q ∈ C)
  have heq_mul (q r : ZMod p) : d * q = r ↔ q = r / d := by
    rw [eq_div_iff hd0, mul_comm d q]
  have hC₀_xyzt (q : ZMod p) : q ∈ C₀ ↔ q ≠ 0 ∧ q ≠ wx ∧ q ≠ wy ∧ q ≠ wz ∧ q ≠ wt := by
    simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, hC]
    have hnot4 : (d * q ≠ 1 ∧ d * q ≠ u ∧ d * q ≠ v ∧ d * q ≠ w) ↔
        (d * q ≠ x ∧ d * q ≠ y ∧ d * q ≠ z ∧ d * q ≠ t) := by
      simp only [← not_or]
      exact not_congr (hset4 (d * q))
    rw [hnot4]
    simp only [Ne, heq_mul, zero_div]
    rfl
  have hex0 : ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
    rcases hip_disj with hgap1 | hgap2
    · exact dualAdjBuild_valid p m ip iq 1 hp hp_eq hm hip1 hgap1 hiq2 (Or.inl rfl)
        hpair_ip hpair_iq wx wy wz wt hwx0 hwy0 hwz0 hwt0
        hwxy hwxz hwxt hwyz hwyt hwzt hmatch_ip hmatch_iq C₀ hC₀_xyzt
    · have hC₀_swap (q : ZMod p) : q ∈ C₀ ↔ q ≠ 0 ∧ q ≠ wz ∧ q ≠ wt ∧ q ≠ wx ∧ q ≠ wy := by
        rw [hC₀_xyzt]
        exact ⟨fun ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, h3, h4, h1, h2⟩,
          fun ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, h3, h4, h1, h2⟩⟩
      have hpair_iq' : waleckiZMod p m iq + waleckiZMod p m (iq + 1) + (-1 : ZMod p) = 0 := by
        linear_combination hpair_iq
      have hpair_ip' : waleckiZMod p m ip + waleckiZMod p m (ip + 1) = (-1 : ZMod p) := by
        linear_combination hpair_ip
      exact dualAdjBuild_valid p m iq ip (-1) hp hp_eq hm (by omega) hgap2 (by omega) (Or.inr rfl)
        hpair_iq' hpair_ip' wz wt wx wy hwz0 hwt0 hwx0 hwy0
        hwzt hwxz.symm hwyz.symm hwxt.symm hwyt.symm hwxy hmatch_iq hmatch_ip C₀ hC₀_swap
  obtain ⟨l₀, hnod0, hset0, hpref0⟩ := hex0
  have hinj : Function.Injective (fun q : ZMod p => d * q) := fun _ _ h => mul_left_cancel₀ hd0 h
  have hsum_d (L : List (ZMod p)) : (L.map (fun q => d * q)).sum = d * L.sum := by
    induction L with
    | nil => simp
    | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l₀.map (fun q => d * q), hnod0.map hinj, ?_, ?_⟩
  · ext r
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqC0 : q ∈ C₀ := by rw [← hset0, List.mem_toFinset]; exact hq
      exact (Finset.mem_filter.mp hqC0).2
    · intro hr
      refine ⟨r / d, ?_, mul_div_cancel₀ r hd0⟩
      rw [← List.mem_toFinset, hset0]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_div_cancel₀ r hd0]; exact hr⟩
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum_d, hsum_d] at h
    exact hpref0 n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hd0 h)

lemma card_eq_four_unpack {α : Type*} [DecidableEq α] {B : Finset α} (hcard : B.card = 4) :
    ∃ b₀ b₁ b₂ b₃ : α,
      b₀ ≠ b₁ ∧ b₀ ≠ b₂ ∧ b₀ ≠ b₃ ∧ b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃ ∧
      B = insert b₀ (insert b₁ (insert b₂ {b₃})) := by
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
  let B₁ := B.erase b₀
  have hcard1 : B₁.card = 3 := by
    dsimp only [B₁]; rw [Finset.card_erase_of_mem hb₀]; omega
  obtain ⟨b₁, hb₁⟩ := Finset.card_pos.mp (by omega : 0 < B₁.card)
  let B₂ := B₁.erase b₁
  have hcard2 : B₂.card = 2 := by
    dsimp only [B₂]; rw [Finset.card_erase_of_mem hb₁]; omega
  obtain ⟨b₂, b₃, h23, hB₂⟩ := Finset.card_eq_two.mp hcard2
  have hb₁_mem : b₁ ≠ b₀ ∧ b₁ ∈ B := Finset.mem_erase.mp hb₁
  have hb₂_in2 : b₂ ∈ B₂ := by rw [hB₂]; simp
  have hb₃_in2 : b₃ ∈ B₂ := by rw [hB₂]; simp
  have hb₂_in1 : b₂ ≠ b₁ ∧ b₂ ∈ B₁ := Finset.mem_erase.mp hb₂_in2
  have hb₃_in1 : b₃ ≠ b₁ ∧ b₃ ∈ B₁ := Finset.mem_erase.mp hb₃_in2
  have hb₂_in0 : b₂ ≠ b₀ ∧ b₂ ∈ B := Finset.mem_erase.mp hb₂_in1.2
  have hb₃_in0 : b₃ ≠ b₀ ∧ b₃ ∈ B := Finset.mem_erase.mp hb₃_in1.2
  refine ⟨b₀, b₁, b₂, b₃, hb₁_mem.1.symm, hb₂_in0.1.symm, hb₃_in0.1.symm,
    hb₂_in1.1.symm, hb₃_in1.1.symm, h23, ?_⟩
  have hEq1 : B₁ = insert b₁ B₂ := (Finset.insert_erase hb₁).symm
  have hEq0 : B = insert b₀ B₁ := (Finset.insert_erase hb₀).symm
  rw [hEq0, hEq1, hB₂]

lemma ordering_of_normalized_quad (p m : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (A : Finset (ZMod p)) (hcard : A.card + 5 = p) (hzero : (0 : ZMod p) ∉ A)
    (hsumA : A.sum id = 0) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  let B : Finset (ZMod p) := Finset.univ \ insert 0 A
  have hBcard : B.card = 4 := by
    dsimp only [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hzero]
    omega
  have hDisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_insert_of_mem hxA)
  have hUnion : A ∪ B = U := by
    ext x
    simp only [U, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase, not_or]
    by_cases hx0 : x = 0
    · subst hx0; simp [hzero]
    · by_cases hxA : x ∈ A <;> simp [hx0, hxA]
  have hU_sum : U.sum id = 0 := univ_erase_zero_sum_eq_zero hp_eq (by omega)
  have hB_sum : B.sum id = 0 := by
    have hu := Finset.sum_union hDisj (f := (id : ZMod p → ZMod p))
    rw [hUnion, hU_sum, hsumA, zero_add] at hu
    exact hu.symm
  obtain ⟨b₀, b₁, b₂, b₃, h01, h02, h03, h12, h13, h23, hB_eq⟩ := card_eq_four_unpack hBcard
  have hmemB (x : ZMod p) : x ∈ B ↔ x ≠ 0 ∧ x ∉ A := by simp [B]
  have hb₀ : b₀ ≠ 0 := ((hmemB b₀).mp (by rw [hB_eq]; simp)).1
  have hb₁ : b₁ ≠ 0 := ((hmemB b₁).mp (by rw [hB_eq]; simp)).1
  have hb₂ : b₂ ≠ 0 := ((hmemB b₂).mp (by rw [hB_eq]; simp)).1
  have hb₃ : b₃ ≠ 0 := ((hmemB b₃).mp (by rw [hB_eq]; simp)).1
  have hb_sum : b₀ + b₁ + b₂ + b₃ = 0 := by
    rw [hB_eq] at hB_sum
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton] at hB_sum
    simpa [add_assoc] using hB_sum
  have hA (x : ZMod p) : x ∈ A ↔ x ≠ 0 ∧ x ≠ b₀ ∧ x ≠ b₁ ∧ x ≠ b₂ ∧ x ≠ b₃ := by
    have hx := hmemB x
    rw [hB_eq] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    constructor
    · intro ha
      have hn : ¬(x = b₀ ∨ x = b₁ ∨ x = b₂ ∨ x = b₃) := fun he => (hx.mp he).2 ha
      refine ⟨fun h0 => hzero (h0 ▸ ha), ?_, ?_, ?_, ?_⟩ <;> (intro he; apply hn; tauto)
    · rintro ⟨hx0, ne0, ne1, ne2, ne3⟩
      by_contra ha
      rcases hx.mpr ⟨hx0, ha⟩ with rfl | rfl | rfl | rfl
      · exact ne0 rfl
      · exact ne1 rfl
      · exact ne2 rfl
      · exact ne3 rfl
  let u : ZMod p := b₁ / b₀
  let v : ZMod p := b₂ / b₀
  let w : ZMod p := b₃ / b₀
  have hne_div0 {q₁ q₂ : ZMod p} (hq : q₁ ≠ q₂) : q₁ / b₀ ≠ q₂ / b₀ := by
    intro h; apply hq
    calc q₁ = b₀ * (q₁ / b₀) := (mul_div_cancel₀ q₁ hb₀).symm
      _ = b₀ * (q₂ / b₀) := by rw [h]
      _ = q₂ := mul_div_cancel₀ q₂ hb₀
  have hu0 : u ≠ 0 := div_ne_zero hb₁ hb₀
  have hv0 : v ≠ 0 := div_ne_zero hb₂ hb₀
  have hw0 : w ≠ 0 := div_ne_zero hb₃ hb₀
  have hu1 : u ≠ 1 := by
    intro h; apply h01
    have := congrArg (fun z => b₀ * z) h
    simpa [u, mul_div_cancel₀ _ hb₀] using this.symm
  have hv1 : v ≠ 1 := by
    intro h; apply h02
    have := congrArg (fun z => b₀ * z) h
    simpa [v, mul_div_cancel₀ _ hb₀] using this.symm
  have hw1 : w ≠ 1 := by
    intro h; apply h03
    have := congrArg (fun z => b₀ * z) h
    simpa [w, mul_div_cancel₀ _ hb₀] using this.symm
  have huv : u ≠ v := hne_div0 h12
  have huw : u ≠ w := hne_div0 h13
  have hvw : v ≠ w := hne_div0 h23
  have hsum_uvw : 1 + u + v + w = 0 := by
    apply mul_left_cancel₀ hb₀
    calc b₀ * (1 + u + v + w)
        = b₀ + b₀ * (b₁ / b₀) + b₀ * (b₂ / b₀) + b₀ * (b₃ / b₀) := by dsimp only [u, v, w]; ring
      _ = b₀ + b₁ + b₂ + b₃ := by
          rw [mul_div_cancel₀ b₁ hb₀, mul_div_cancel₀ b₂ hb₀, mul_div_cancel₀ b₃ hb₀]
      _ = b₀ * 0 := by rw [hb_sum, mul_zero]
  let C : Finset (ZMod p) := Finset.univ.filter (fun x => b₀ * x ∈ A)
  have he (x y : ZMod p) : b₀ * x = y ↔ x = y / b₀ := by rw [eq_div_iff hb₀, mul_comm b₀ x]
  have hnorm (x : ZMod p) : x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hA, Ne, he, zero_div, div_self hb₀]
    rfl
  obtain ⟨l, hnodup, hset, hprefix⟩ :=
    odd_prime_normalized_t5_zerosum p m hp hp_eq hm u v w hu0 hv0 hw0 hu1 hv1 hw1 huv huw hvw hsum_uvw C hnorm
  have hinj : Function.Injective (fun x : ZMod p => b₀ * x) := fun _ _ h => mul_left_cancel₀ hb₀ h
  have hsum_b0 (L : List (ZMod p)) : (L.map (fun x => b₀ * x)).sum = b₀ * L.sum := by
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l.map (fun x => b₀ * x), hnodup.map hinj, ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyC : y ∈ C := by rw [← hset, List.mem_toFinset]; exact hy
      exact (Finset.mem_filter.mp hyC).2
    · intro hx
      refine ⟨x / b₀, ?_, mul_div_cancel₀ x hb₀⟩
      rw [← List.mem_toFinset, hset]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_div_cancel₀ x hb₀]; exact hx⟩
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum_b0, hsum_b0] at h
    exact hprefix n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hb₀ h)

lemma prime_le_ten_le_seven {p : ℕ} (hp10 : p ≤ 10) (hp : p.Prime) : p ≤ 7 := by
  by_cases hp7 : p ≤ 7
  · exact hp7
  · by_cases h8 : p = 8
    · subst h8; exact False.elim ((by decide : ¬ Nat.Prime 8) hp)
    · by_cases h9 : p = 9
      · subst h9; exact False.elim ((by decide : ¬ Nat.Prime 9) hp)
      · have h10 : p = 10 := by omega
        subst h10; exact False.elim ((by decide : ¬ Nat.Prime 10) hp)

theorem erdos_475_t_eq_p_sub_five_zerosum :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 5 = p → (0 : ZMod p) ∉ A → A.sum id = 0 →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  intro p hp A hcard hzero hsumA
  by_cases hp10 : p ≤ 10
  · have hp7 : p ≤ 7 := prime_le_ten_le_seven hp10 hp
    obtain ⟨l, hl⟩ := Erdos475.erdos_475.variants.card_le_three A hzero (by omega)
    exact ⟨l, (Erdos475.validOrdering_iff_isValidOrdering A l).mp hl⟩
  · have hmod : p % 2 = 1 := by
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    exact ordering_of_normalized_quad p (p / 2) hp (by omega) (by omega) A hcard hzero hsumA

theorem erdos_475_t_eq_p_sub_five_antipodal :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 5 = p → (0 : ZMod p) ∉ A →
      (∃ x : ZMod p, x ≠ 0 ∧ x ∉ A ∧ -x ∉ A) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  intro p hp A hcard hzero hanti
  by_cases hp10 : p ≤ 10
  · have hp7 : p ≤ 7 := prime_le_ten_le_seven hp10 hp
    obtain ⟨l, hl⟩ := Erdos475.erdos_475.variants.card_le_three A hzero (by omega)
    exact ⟨l, (Erdos475.validOrdering_iff_isValidOrdering A l).mp hl⟩
  · have hmod : p % 2 = 1 := by
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    let m : ℕ := p / 2
    have hp_eq : p = 2 * m + 1 := by dsimp only [m]; omega
    have hm : 5 ≤ m := by dsimp only [m]; omega
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨a, ha0, ha_notA, hna_notA⟩ := hanti
    have h2_cast : (2 : ZMod p) ≠ 0 := by
      simpa using (natCast_ne_zero_of_lt (p := p) (k := 2) (by omega) (by omega))
    have ha_ne_na : a ≠ -a := by
      intro h; apply ha0; apply mul_left_cancel₀ h2_cast; linear_combination h
    have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha0
    let B : Finset (ZMod p) := Finset.univ \ insert 0 A
    have hBcard : B.card = 4 := by
      dsimp only [B]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hzero]
      omega
    have hmemB (x : ZMod p) : x ∈ B ↔ x ≠ 0 ∧ x ∉ A := by simp [B]
    have haB : a ∈ B := (hmemB a).mpr ⟨ha0, ha_notA⟩
    have hnaB : -a ∈ B := (hmemB (-a)).mpr ⟨hna0, hna_notA⟩
    let B₁ : Finset (ZMod p) := B.erase a
    have hB1card : B₁.card = 3 := by
      dsimp only [B₁]; rw [Finset.card_erase_of_mem haB]; omega
    have hnaB1 : -a ∈ B₁ := Finset.mem_erase.mpr ⟨ha_ne_na.symm, hnaB⟩
    let B₂ : Finset (ZMod p) := B₁.erase (-a)
    have hB2card : B₂.card = 2 := by
      dsimp only [B₂]; rw [Finset.card_erase_of_mem hnaB1]; omega
    obtain ⟨r, s, hrs, hB₂⟩ := Finset.card_eq_two.mp hB2card
    have hr_in2 : r ∈ B₂ := by rw [hB₂]; simp
    have hs_in2 : s ∈ B₂ := by rw [hB₂]; simp
    have hr_in1 : r ≠ -a ∧ r ∈ B₁ := Finset.mem_erase.mp hr_in2
    have hs_in1 : s ≠ -a ∧ s ∈ B₁ := Finset.mem_erase.mp hs_in2
    have hr_in0 : r ≠ a ∧ r ∈ B := Finset.mem_erase.mp hr_in1.2
    have hs_in0 : s ≠ a ∧ s ∈ B := Finset.mem_erase.mp hs_in1.2
    have hr0 : r ≠ 0 := ((hmemB r).mp hr_in0.2).1
    have hs0 : s ≠ 0 := ((hmemB s).mp hs_in0.2).1
    have hB_eq : B = insert a (insert (-a) (insert r {s})) := by
      have h1 : B₁ = insert (-a) B₂ := (Finset.insert_erase hnaB1).symm
      have h0 : B = insert a B₁ := (Finset.insert_erase haB).symm
      rw [h0, h1, hB₂]
    have hA (x : ZMod p) : x ∈ A ↔ x ≠ 0 ∧ x ≠ a ∧ x ≠ -a ∧ x ≠ r ∧ x ≠ s := by
      have hx := hmemB x
      rw [hB_eq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      constructor
      · intro hxA
        have hn : ¬(x = a ∨ x = -a ∨ x = r ∨ x = s) := fun he => (hx.mp he).2 hxA
        refine ⟨fun h0 => hzero (h0 ▸ hxA),
          fun h => hn (Or.inl h),
          fun h => hn (Or.inr (Or.inl h)),
          fun h => hn (Or.inr (Or.inr (Or.inl h))),
          fun h => hn (Or.inr (Or.inr (Or.inr h)))⟩
      · rintro ⟨hx0, hxa, hxna, hxr, hxs⟩
        by_contra hxA
        rcases hx.mpr ⟨hx0, hxA⟩ with rfl | rfl | rfl | rfl
        · exact hxa rfl
        · exact hxna rfl
        · exact hxr rfl
        · exact hxs rfl
    by_cases hrs_sum : r + s = 0
    · let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
      have hDisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_insert_of_mem hxA)
      have hUnion : A ∪ B = U := by
        ext x
        simp only [U, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase, not_or]
        by_cases hx0 : x = 0
        · subst hx0; simp [hzero]
        · by_cases hxA : x ∈ A <;> simp [hx0, hxA]
      have hU_sum : U.sum id = 0 := univ_erase_zero_sum_eq_zero hp_eq (by omega)
      have hB_sum : B.sum id = 0 := by
        rw [hB_eq,
            Finset.sum_insert (by simp [ha_ne_na, hr_in0.1.symm, hs_in0.1.symm]),
            Finset.sum_insert (by simp [hr_in1.1.symm, hs_in1.1.symm]),
            Finset.sum_insert (by simp [hrs]),
            Finset.sum_singleton]
        simp only [id]
        linear_combination hrs_sum
      have hA_sum : A.sum id = 0 := by
        have hu := Finset.sum_union hDisj (f := (id : ZMod p → ZMod p))
        rw [hUnion, hU_sum, hB_sum, add_zero] at hu
        exact hu.symm
      exact erdos_475_t_eq_p_sub_five_zerosum p hp A hcard hzero hA_sum
    · exact scale_any_antipodal_quad hp hp_eq hm a r s ha0 hr0 hs0
        hr_in0.1 hr_in1.1 hs_in0.1 hs_in1.1 hrs hrs_sum A hA

theorem erdos_475_t_eq_p_sub_five_zerosum_or_antipodal :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 5 = p → (0 : ZMod p) ∉ A →
      (A.sum id = 0 ∨ ∃ x : ZMod p, x ≠ 0 ∧ x ∉ A ∧ -x ∉ A) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  intro p hp A hcard hzero hcond
  rcases hcond with hsum0 | hanti
  · exact erdos_475_t_eq_p_sub_five_zerosum p hp A hcard hzero hsum0
  · exact erdos_475_t_eq_p_sub_five_antipodal p hp A hcard hzero hanti


lemma elemNat_seam_vals {m i : ℕ} (hm : 5 ≤ m)
    (hi : i = 2 * (m / 2) ∨ i = 2 * (m / 2) + 1) :
    elemNat m i = m + 1 ∨ elemNat m i = m + 2 := by
  rcases hi with rfl | rfl
  · have hdiv : (2 * (m / 2) - 1) / 2 = m / 2 - 1 := by omega
    unfold elemNat; dsimp only []
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), hdiv]
    omega
  · have hsub : (2 * (m / 2) + 1) - (2 * (m / 2) + 1) = 0 := by omega
    unfold elemNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hsub, if_pos rfl]
    omega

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
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]; omega
  have hCardF : full.toFinset.card = 2 * m := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : full.toFinset = U := Finset.eq_of_subset_of_card_le hSub (by omega)
  have hxU : x ∈ full.toFinset := by
    rw [hEq]; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  rw [List.mem_toFinset, waleckiSeqAux_mem] at hxU
  obtain ⟨j, hj, heq⟩ := hxU
  exact ⟨j, hj, by simpa using heq⟩

lemma scale_valid_ordering_k5d {p : ℕ} [Fact p.Prime] {C₀ C : Finset (ZMod p)} {l₀ : List (ZMod p)}
    (d : ZMod p) (hd : d ≠ 0)
    (hmem : ∀ x, x ∈ C₀ ↔ d * x ∈ C)
    (hvalid : Erdos475.IsValidOrdering C₀ l₀) :
    Erdos475.IsValidOrdering C (l₀.map (fun x => d * x)) := by
  obtain ⟨hnodup, hset, hprefix⟩ := hvalid
  have hinj : Function.Injective (fun x : ZMod p => d * x) := fun _ _ h => mul_left_cancel₀ hd h
  have hsum (w : List (ZMod p)) : (w.map (fun x => d * x)).sum = d * w.sum := by
    induction w with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨hnodup.map hinj, ?_, ?_⟩
  · ext x
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply (hmem y).mp
      rw [← hset, List.mem_toFinset]; exact hy
    · intro hx
      refine ⟨x / d, ?_, mul_div_cancel₀ x hd⟩
      rw [← List.mem_toFinset, hset, hmem, mul_div_cancel₀ _ hd]; exact hx
  · intro n₁ hn₁ n₂ hn₂ h
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum, hsum] at h
    exact hprefix n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hd h)

lemma finset_sub_not_closed {p : ℕ} [Fact p.Prime] (F : Finset (ZMod p)) (S : ZMod p)
    (hcard_ne0 : ((F.card : ℕ) : ZMod p) ≠ 0) (hS : S ≠ 0)
    (hclosed : ∀ y ∈ F, y - S ∈ F) : False := by
  have hinj : Function.Injective (fun y : ZMod p => y - S) := fun a b h => sub_left_inj.mp h
  have hSub : F.image (fun y => y - S) ⊆ F := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    exact hclosed y hy
  have hCardImg : (F.image (fun y => y - S)).card = F.card := Finset.card_image_of_injective F hinj
  have hEq : F.image (fun y => y - S) = F := Finset.eq_of_subset_of_card_le hSub (by omega)
  have hsum1 : (∑ z ∈ F.image (fun y => y - S), z) = ∑ z ∈ F, z := by rw [hEq]
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hsum1
  have hsum2 : (∑ y ∈ F, (y - S)) = (∑ y ∈ F, y) - ((F.card : ℕ) : ZMod p) * S := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hsum2] at hsum1
  have hmul0 : ((F.card : ℕ) : ZMod p) * S = 0 := by linear_combination -hsum1
  exact mul_ne_zero hcard_ne0 hS hmul0

lemma exists_good_leftover_k5d {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p)
    (u v w : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hw0 : w ≠ 0)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (hw1 : w ≠ 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hS : 1 + u + v + w ≠ 0) :
    ∃ wStar ∈ ({1, u, v, w} : Finset (ZMod p)),
      wStar ≠ 1 + u + v + w ∧ (wStar - (1 + u + v + w)) ∉ ({1, u, v, w} : Finset (ZMod p)) := by
  let S : ZMod p := 1 + u + v + w
  let B : Finset (ZMod p) := {1, u, v, w}
  have h2ne0 : ((2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  have h3ne0 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  have h4ne0 : ((4 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  have h9ne0 : (9 : ZMod p) ≠ 0 := by
    change ((9 : ℕ) : ZMod p) ≠ 0
    exact natCast_ne_zero_of_lt (by omega) (by omega)
  have hBcard : B.card = 4 := by
    dsimp only [B]
    rw [Finset.card_insert_of_notMem (by simp [hu1.symm, hv1.symm, hw1.symm]),
        Finset.card_insert_of_notMem (by simp [huv, huw]),
        Finset.card_insert_of_notMem (by simp [hvw]),
        Finset.card_singleton]
  have hBsum : (∑ y ∈ B, y) = S := by
    dsimp only [B, S]
    rw [Finset.sum_insert (by simp [hu1.symm, hv1.symm, hw1.symm]),
        Finset.sum_insert (by simp [huv, huw]),
        Finset.sum_insert (by simp [hvw]),
        Finset.sum_singleton]
    ring
  have h0notB : (0 : ZMod p) ∉ B := by
    dsimp only [B]; simp [one_ne_zero, hu0.symm, hv0.symm, hw0.symm]
  by_contra hall
  push_neg at hall
  have hRule (y : ZMod p) (hy : y ∈ B) : y = S ∨ y - S ∈ B := by
    by_cases hys : y = S
    · exact Or.inl hys
    · exact Or.inr (hall y hy hys)
  have hSinB : S ∈ B := by
    by_contra hSno
    apply finset_sub_not_closed B S (by rw [hBcard]; exact h4ne0) hS
    intro y hy
    rcases hRule y hy with rfl | hmem
    · exact False.elim (hSno hy)
    · exact hmem
  let B3 : Finset (ZMod p) := B.erase S
  have hB3card : B3.card = 3 := by rw [Finset.card_erase_of_mem hSinB, hBcard]
  have h2SinB3 : 2 * S ∈ B3 := by
    by_contra h2Sno
    apply finset_sub_not_closed B3 S (by rw [hB3card]; exact h3ne0) hS
    intro y hy
    have hyB : y ∈ B := Finset.mem_of_mem_erase hy
    have hyS : y ≠ S := Finset.ne_of_mem_erase hy
    rcases hRule y hyB with h_eq | hmem
    · exact False.elim (hyS h_eq)
    · refine Finset.mem_erase.mpr ⟨?_, hmem⟩
      intro hsubS
      have hy2 : y = 2 * S := by linear_combination hsubS
      exact h2Sno (hy2 ▸ hy)
  let B2 : Finset (ZMod p) := B3.erase (2 * S)
  have hB2card : B2.card = 2 := by rw [Finset.card_erase_of_mem h2SinB3, hB3card]
  have h3SinB2 : 3 * S ∈ B2 := by
    by_contra h3Sno
    apply finset_sub_not_closed B2 S (by rw [hB2card]; exact h2ne0) hS
    intro y hy
    have hyB3 : y ∈ B3 := Finset.mem_of_mem_erase hy
    have hy2S : y ≠ 2 * S := Finset.ne_of_mem_erase hy
    have hyB : y ∈ B := Finset.mem_of_mem_erase hyB3
    have hyS : y ≠ S := Finset.ne_of_mem_erase hyB3
    rcases hRule y hyB with h_eq | hmem
    · exact False.elim (hyS h_eq)
    · have hneS : y - S ≠ S := fun h => hy2S (by linear_combination h)
      have hne2S : y - S ≠ 2 * S := fun h => h3Sno ((by linear_combination h : y = 3 * S) ▸ hy)
      exact Finset.mem_erase.mpr ⟨hne2S, Finset.mem_erase.mpr ⟨hneS, hmem⟩⟩
  let B1 : Finset (ZMod p) := B2.erase (3 * S)
  have hB1card : B1.card = 1 := by rw [Finset.card_erase_of_mem h3SinB2, hB2card]
  obtain ⟨q, hqEq⟩ := Finset.card_eq_one.mp hB1card
  have hqMem1 : q ∈ B1 := by rw [hqEq]; simp
  have hqNe3S : q ≠ 3 * S := Finset.ne_of_mem_erase hqMem1
  have hqMem2 : q ∈ B2 := Finset.mem_of_mem_erase hqMem1
  have hqNe2S : q ≠ 2 * S := Finset.ne_of_mem_erase hqMem2
  have hqMem3 : q ∈ B3 := Finset.mem_of_mem_erase hqMem2
  have hqNeS : q ≠ S := Finset.ne_of_mem_erase hqMem3
  have hqMemB : q ∈ B := Finset.mem_of_mem_erase hqMem3
  have hqSubB : q - S ∈ B := by
    rcases hRule q hqMemB with h_eq | hmem
    · exact False.elim (hqNeS h_eq)
    · exact hmem
  have hqSubNeS : q - S ≠ S := fun h => hqNe2S (by linear_combination h)
  have hqSubNe2S : q - S ≠ 2 * S := fun h => hqNe3S (by linear_combination h)
  have hqSubMem2 : q - S ∈ B2 :=
    Finset.mem_erase.mpr ⟨hqSubNe2S, Finset.mem_erase.mpr ⟨hqSubNeS, hqSubB⟩⟩
  have hq4S : q = 4 * S := by
    by_cases h3 : q - S = 3 * S
    · linear_combination h3
    · have hqSubMem1 : q - S ∈ B1 := Finset.mem_erase.mpr ⟨h3, hqSubMem2⟩
      rw [hqEq, Finset.mem_singleton] at hqSubMem1
      exact False.elim (hS (by linear_combination -hqSubMem1))
  have h2SinB : 2 * S ∈ B := Finset.mem_of_mem_erase h2SinB3
  have h3SinB : 3 * S ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3SinB2)
  have h4SinB : 4 * S ∈ B := hq4S ▸ hqMemB
  have h2ne1 : 2 * S ≠ S := fun h => hS (by linear_combination h)
  have h3ne1 : 3 * S ≠ S := fun h => mul_ne_zero h2ne0 hS (by linear_combination h)
  have h3ne2 : 3 * S ≠ 2 * S := fun h => hS (by linear_combination h)
  have h4ne1 : 4 * S ≠ S := fun h => mul_ne_zero h3ne0 hS (by linear_combination h)
  have h4ne2 : 4 * S ≠ 2 * S := fun h => mul_ne_zero h2ne0 hS (by linear_combination h)
  have h4ne3 : 4 * S ≠ 3 * S := fun h => hS (by linear_combination h)
  let AP : Finset (ZMod p) := {S, 2 * S, 3 * S, 4 * S}
  have hAPsub : AP ⊆ B := by
    intro z hz
    dsimp only [AP] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hSinB
    · exact h2SinB
    · exact h3SinB
    · exact h4SinB
  have hAPcard : AP.card = 4 := by
    dsimp only [AP]
    rw [Finset.card_insert_of_notMem (by simp [h2ne1.symm, h3ne1.symm, h4ne1.symm]),
        Finset.card_insert_of_notMem (by simp [h3ne2.symm, h4ne2.symm]),
        Finset.card_insert_of_notMem (by simp [h4ne3.symm]),
        Finset.card_singleton]
  have hAPeq : AP = B := Finset.eq_of_subset_of_card_le hAPsub (by omega)
  have hAPsum : (∑ z ∈ AP, z) = 10 * S := by
    dsimp only [AP]
    rw [Finset.sum_insert (by simp [h2ne1.symm, h3ne1.symm, h4ne1.symm]),
        Finset.sum_insert (by simp [h3ne2.symm, h4ne2.symm]),
        Finset.sum_insert (by simp [h4ne3.symm]),
        Finset.sum_singleton]
    ring
  rw [← hAPeq, hAPsum] at hBsum
  exact mul_ne_zero h9ne0 hS (by linear_combination hBsum)

lemma pigeonhole_three_avoid_two {p : ℕ} [Fact p.Prime] (h3ne0 : (3 : ZMod p) ≠ 0)
    (t₁ t₂ t₃ T : ZMod p) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    (3 * t₁ ≠ T ∧ t₁ ≠ 3 * T) ∨ (3 * t₂ ≠ T ∧ t₂ ≠ 3 * T) ∨ (3 * t₃ ≠ T ∧ t₃ ≠ 3 * T) := by
  by_cases h1a : 3 * t₁ = T
  · by_cases h2b : t₂ = 3 * T
    · right; right
      refine ⟨?_, ?_⟩
      · intro h3a
        apply h13
        exact mul_left_cancel₀ h3ne0 (h1a.trans h3a.symm)
      · intro h3b
        exact h23 (h2b.trans h3b.symm)
    · right; left
      refine ⟨?_, h2b⟩
      intro h2a
      apply h12
      exact mul_left_cancel₀ h3ne0 (h1a.trans h2a.symm)
  · by_cases h1b : t₁ = 3 * T
    · by_cases h2a : 3 * t₂ = T
      · right; right
        refine ⟨?_, ?_⟩
        · intro h3a
          apply h23
          exact mul_left_cancel₀ h3ne0 (h2a.trans h3a.symm)
        · intro h3b
          exact h13 (h1b.trans h3b.symm)
      · right; left
        exact ⟨h2a, fun h2b => h12 (h1b.trans h2b.symm)⟩
    · left
      exact ⟨h1a, h1b⟩

lemma k5d_single_choice_solve {p m : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (x y z wStar : ZMod p)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hz0 : z ≠ 0) (hw0 : wStar ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ wStar)
    (hyz : y ≠ z) (hyw : y ≠ wStar) (hzw : z ≠ wStar)
    (hxy_sum : x + y ≠ 0)
    (hw_ne_S : wStar ≠ x + y + z + wStar)
    (hw_sub_not : wStar - (x + y + z + wStar) ≠ x ∧
      wStar - (x + y + z + wStar) ≠ y ∧
      wStar - (x + y + z + wStar) ≠ z ∧
      wStar - (x + y + z + wStar) ≠ wStar)
    (hz_ne_A : 3 * z ≠ x + y + z)
    (hz_ne_D2 : z ≠ 3 * (x + y + z))
    (C : Finset (ZMod p))
    (hC : ∀ q, q ∈ C ↔ q ≠ 0 ∧ q ≠ x ∧ q ≠ y ∧ q ≠ z ∧ q ≠ wStar) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  let S : ZMod p := x + y + z + wStar
  let T : ZMod p := x + y + z
  have hT_ne0 : T ≠ 0 := fun h0 => hw_ne_S (by dsimp only [T] at h0; linear_combination -h0)
  let d : ZMod p := -(x + y)
  have hd : d ≠ 0 := neg_ne_zero.mpr hxy_sum
  obtain ⟨ix, hix, hwx⟩ := waleckiZMod_surj hp_eq hm1 (x / d) (div_ne_zero hx0 hd)
  obtain ⟨iy, hiy, hwy⟩ := waleckiZMod_surj hp_eq hm1 (y / d) (div_ne_zero hy0 hd)
  obtain ⟨cp, hcp, hwcp⟩ := waleckiZMod_surj hp_eq hm1 (z / d) (div_ne_zero hz0 hd)
  obtain ⟨cc, hcc, hwcc⟩ := waleckiZMod_surj hp_eq hm1 (wStar / d) (div_ne_zero hw0 hd)
  have hdiv_ne {a b : ZMod p} (hab : a ≠ b) : a / d ≠ b / d := by
    intro h
    have hm_eq := congrArg (fun q : ZMod p => q * d) h
    simp only [div_mul_cancel₀ _ hd] at hm_eq
    exact hab hm_eq
  have hne_xy : ix ≠ iy := fun h => hdiv_ne hxy (hwx.symm.trans (h ▸ hwy))
  have hne_zx : cp ≠ ix := fun h => hdiv_ne hxz.symm (hwcp.symm.trans (h ▸ hwx))
  have hne_zy : cp ≠ iy := fun h => hdiv_ne hyz.symm (hwcp.symm.trans (h ▸ hwy))
  have hne_wx : cc ≠ ix := fun h => hdiv_ne hxw.symm (hwcc.symm.trans (h ▸ hwx))
  have hne_wy : cc ≠ iy := fun h => hdiv_ne hyw.symm (hwcc.symm.trans (h ▸ hwy))
  have hne_zw : cp ≠ cc := fun h => hdiv_ne hzw (hwcp.symm.trans (h ▸ hwcc))
  let qv := min ix iy
  let qw := max ix iy
  have hlt_q : qv < qw := by
    rcases lt_trichotomy ix iy with h | h | h
    · simp [qv, qw, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
    · exact False.elim (hne_xy h)
    · simp [qv, qw, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
  have hqw_lt : qw < 2 * m := max_lt hix hiy
  have hqv_lt : qv < 2 * m := lt_trans hlt_q hqw_lt
  have hp0_cast : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
    rw [← hp_eq]; exact ZMod.natCast_self p
  have h2m_neg1 : ((2 * m : ℕ) : ZMod p) = -1 :=
    eq_neg_of_add_eq_zero_left (by simpa [Nat.cast_add] using hp0_cast)
  have hsum_zmod : waleckiZMod p m qv + waleckiZMod p m qw = ((2 * m : ℕ) : ZMod p) := by
    have hpair : waleckiZMod p m qv + waleckiZMod p m qw =
        waleckiZMod p m ix + waleckiZMod p m iy := by
      rcases le_total ix iy with h | h
      · simp [qv, qw, min_eq_left h, max_eq_right h]
      · simp [qv, qw, min_eq_right h, max_eq_left h, add_comm]
    have hneg1 : x / d + y / d = -1 := by
      rw [← add_div]; dsimp only [d]; rw [div_neg, div_self hxy_sum]
    rw [hpair, hwx, hwy, hneg1, h2m_neg1]
  have hsum_nat : elemNat m qv + elemNat m qw = 2 * m := by
    obtain ⟨b1a, b1b⟩ := elemNat_bounds hm1 hqv_lt
    obtain ⟨b2a, b2b⟩ := elemNat_bounds hm1 hqw_lt
    have hcast : ((elemNat m qv + elemNat m qw : ℕ) : ZMod p) = ((2 * m : ℕ) : ZMod p) := by
      simpa [waleckiZMod, Nat.cast_add] using hsum_zmod
    have hv := congrArg ZMod.val hcast
    simp only [ZMod.val_natCast] at hv
    have h2m_mod : (2 * m) % p = 2 * m := Nat.mod_eq_of_lt (by omega)
    rw [h2m_mod] at hv
    by_cases hlt_p : elemNat m qv + elemNat m qw < p
    · rw [Nat.mod_eq_of_lt hlt_p] at hv; exact hv
    · have hge_p : p ≤ elemNat m qv + elemNat m qw := by omega
      have hlt_sub : elemNat m qv + elemNat m qw - p < p := by omega
      rw [Nat.mod_eq_sub_mod hge_p, Nat.mod_eq_of_lt hlt_sub] at hv; omega
  obtain ⟨hqv1, hqv2, hqv_odd, hqw_eq⟩ := elemNat_adj_of_sum_two_mul_any hm hlt_q hqw_lt hsum_nat
  have hcp_ne0 : cp ≠ 0 := by
    intro h0; subst h0
    have hw0_val : waleckiZMod p m 0 = ((m : ℕ) : ZMod p) := by simp [waleckiZMod, elemNat_zero]
    have hzd : z / d = ((m : ℕ) : ZMod p) := hwcp.symm.trans hw0_val
    have hmul : z = ((m : ℕ) : ZMod p) * d := (div_eq_iff hd).mp hzd
    have h2m : 2 * ((m : ℕ) : ZMod p) = -1 := by
      rw [← h2m_neg1]; push_cast; ring
    have h2z : 2 * z = -d := by
      calc 2 * z = (2 * ((m : ℕ) : ZMod p)) * d := by rw [hmul]; ring
        _ = (-1) * d := by rw [h2m]
        _ = -d := by ring
    exact hz_ne_A (by dsimp only [d, T] at h2z ⊢; linear_combination h2z)
  have hcp_ne1 : cp ≠ 1 := by
    intro h1; subst h1
    have hw1_val : waleckiZMod p m 1 = 1 := by simp [waleckiZMod, elemNat_one hm2]
    have hzd : z / d = 1 := hwcp.symm.trans hw1_val
    have hmul : z = d := by simpa using (div_eq_iff hd).mp hzd
    exact hT_ne0 (by dsimp only [d, T] at hmul ⊢; linear_combination hmul)
  have hcp_not_seam : cp ≠ 2 * (m / 2) ∧ cp ≠ 2 * (m / 2) + 1 := by
    have hcheck (hseam : cp = 2 * (m / 2) ∨ cp = 2 * (m / 2) + 1) : False := by
      rcases elemNat_seam_vals hm hseam with hm1_val | hm2_val
      · have hzd : z / d = ((m + 1 : ℕ) : ZMod p) := by
          simpa [waleckiZMod, hm1_val] using hwcp.symm
        have hmul : z = ((m + 1 : ℕ) : ZMod p) * d := (div_eq_iff hd).mp hzd
        have h2m1 : 2 * ((m + 1 : ℕ) : ZMod p) = 1 := by
          have hc : ((2 * m + 1 : ℕ) : ZMod p) + 1 = 1 := by rw [hp0_cast, zero_add]
          have hc' : (2 * ((m + 1 : ℕ) : ZMod p)) = ((2 * m + 1 : ℕ) : ZMod p) + 1 := by
            push_cast; ring
          rw [hc', hc]
        have h2z : 2 * z = d := by
          calc 2 * z = (2 * ((m + 1 : ℕ) : ZMod p)) * d := by rw [hmul]; ring
            _ = 1 * d := by rw [h2m1]
            _ = d := one_mul d
        exact hw_sub_not.2.2.1 (by dsimp only [d] at h2z; linear_combination -h2z)
      · have hzd : z / d = ((m + 2 : ℕ) : ZMod p) := by
          simpa [waleckiZMod, hm2_val] using hwcp.symm
        have hmul : z = ((m + 2 : ℕ) : ZMod p) * d := (div_eq_iff hd).mp hzd
        have h2m2 : 2 * ((m + 2 : ℕ) : ZMod p) = 3 := by
          have hc : ((2 * m + 1 : ℕ) : ZMod p) + 3 = 3 := by rw [hp0_cast, zero_add]
          have hc' : (2 * ((m + 2 : ℕ) : ZMod p)) = ((2 * m + 1 : ℕ) : ZMod p) + 3 := by
            push_cast; ring
          rw [hc', hc]
        have h2z : 2 * z = 3 * d := by
          calc 2 * z = (2 * ((m + 2 : ℕ) : ZMod p)) * d := by rw [hmul]; ring
            _ = 3 * d := by rw [h2m2]
        exact hz_ne_D2 (by dsimp only [d, T] at h2z ⊢; linear_combination -h2z)
    exact ⟨fun h => hcheck (.inl h), fun h => hcheck (.inr h)⟩
  let pB : ℕ := if cp % 2 = 0 then cp else cp - 1
  let e_idx : ℕ := if cp % 2 = 0 then cp + 1 else cp - 1
  have hpB1 : 2 ≤ pB := by dsimp only [pB]; split_ifs <;> omega
  have hpB2 : pB ≤ 2 * m - 2 := by dsimp only [pB]; split_ifs <;> omega
  have hpB_ev : pB % 2 = 0 := by dsimp only [pB]; split_ifs <;> omega
  have hpB_ns : pB ≠ 2 * (m / 2) := by
    have := hcp_not_seam.1; have := hcp_not_seam.2
    dsimp only [pB]; split_ifs <;> omega
  have he_lt : e_idx < 2 * m := by dsimp only [e_idx]; split_ifs <;> omega
  have he_pB : e_idx = pB ∨ e_idx = pB + 1 := by
    dsimp only [e_idx, pB]; split_ifs
    · right; rfl
    · left; rfl
  have hcp_pB : cp = pB ∨ cp = pB + 1 := by
    dsimp only [pB]; split_ifs
    · left; rfl
    · right; omega
  have he_ne_cp : e_idx ≠ cp := by dsimp only [e_idx]; split_ifs <;> omega
  have hsum_cp_e : waleckiZMod p m cp + waleckiZMod p m e_idx = 1 := by
    have hpb_sum := waleckiZMod_even_nonseam_pair_sum hp_eq hm hpB1 hpB2 hpB_ev hpB_ns
    by_cases hpar : cp % 2 = 0
    · have h1 : cp = pB := by dsimp only [pB]; rw [if_pos hpar]
      have h2 : e_idx = pB + 1 := by dsimp only [e_idx]; rw [if_pos hpar, h1]
      rw [h1, h2]; exact hpb_sum
    · have h1 : cp = pB + 1 := by dsimp only [pB]; rw [if_neg hpar]; omega
      have h2 : e_idx = pB := by dsimp only [e_idx, pB]; rw [if_neg hpar, if_neg hpar]
      rw [h1, h2, add_comm]; exact hpb_sum
  have hwe_val : waleckiZMod p m e_idx = (wStar - S) / d := by
    have h1 : waleckiZMod p m e_idx = 1 - z / d := by
      rw [← hwcp]; linear_combination hsum_cp_e
    have h2 : 1 - z / d = (d - z) / d := by
      rw [sub_div, div_self hd]
    have h3 : d - z = wStar - S := by dsimp only [d, S]; ring
    rw [h1, h2, h3]
  have he_ne_ix : e_idx ≠ ix := fun h =>
    hdiv_ne hw_sub_not.1 ((h ▸ hwe_val).symm.trans hwx)
  have he_ne_iy : e_idx ≠ iy := fun h =>
    hdiv_ne hw_sub_not.2.1 ((h ▸ hwe_val).symm.trans hwy)
  have he_ne_cc : e_idx ≠ cc := fun h =>
    hdiv_ne hw_sub_not.2.2.2 ((h ▸ hwe_val).symm.trans hwcc)
  have hcp_disj_q : cp ≠ qv ∧ cp ≠ qv + 1 := by
    rw [← hqw_eq]
    rcases le_total ix iy with h | h
    · simp [qv, qw, min_eq_left h, max_eq_right h, hne_zx, hne_zy]
    · simp [qv, qw, min_eq_right h, max_eq_left h, hne_zx, hne_zy]
  have hcc_disj_q : cc ≠ qv ∧ cc ≠ qv + 1 := by
    rw [← hqw_eq]
    rcases le_total ix iy with h | h
    · simp [qv, qw, min_eq_left h, max_eq_right h, hne_wx, hne_wy]
    · simp [qv, qw, min_eq_right h, max_eq_left h, hne_wx, hne_wy]
  have he_disj_q : e_idx ≠ qv ∧ e_idx ≠ qv + 1 := by
    rw [← hqw_eq]
    rcases le_total ix iy with h | h
    · simp [qv, qw, min_eq_left h, max_eq_right h, he_ne_ix, he_ne_iy]
    · simp [qv, qw, min_eq_right h, max_eq_left h, he_ne_ix, he_ne_iy]
  have hpB_disj_q : qv + 2 ≤ pB ∨ pB + 2 ≤ qv := by
    have := hcp_disj_q.1; have := hcp_disj_q.2
    have := he_disj_q.1; have := he_disj_q.2
    dsimp only [pB, e_idx] at *
    split_ifs at * <;> omega
  have hcc_ne_pB0 : cc ≠ pB := by
    dsimp only [pB, e_idx] at *
    split_ifs at * <;> [exact hne_zw.symm; exact he_ne_cc.symm]
  have hcc_ne_pB1 : cc ≠ pB + 1 := by
    dsimp only [pB, e_idx] at *
    split_ifs at *
    · exact he_ne_cc.symm
    · intro h; apply hne_zw; omega
  let c₁ := min cp cc
  let c₂ := max cp cc
  have hc1_lt : c₁ < c₂ := by
    rcases lt_trichotomy cp cc with h | h | h
    · simp [c₁, c₂, min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
    · exact False.elim (hne_zw h)
    · simp [c₁, c₂, min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
  have hc2_lt : c₂ < 2 * m := max_lt hcp hcc
  have hdisj1 : c₁ ≠ qv ∧ c₁ ≠ qv + 1 := by
    rcases le_total cp cc with h | h
    · simpa [c₁, min_eq_left h] using hcp_disj_q
    · simpa [c₁, min_eq_right h] using hcc_disj_q
  have hdisj2 : c₂ ≠ qv ∧ c₂ ≠ qv + 1 := by
    rcases le_total cp cc with h | h
    · simpa [c₂, max_eq_right h] using hcc_disj_q
    · simpa [c₂, max_eq_left h] using hcp_disj_q
  have he_not_forb : e_idx ≠ qv ∧ e_idx ≠ qv + 1 ∧ e_idx ≠ c₁ ∧ e_idx ≠ c₂ := by
    refine ⟨he_disj_q.1, he_disj_q.2, ?_, ?_⟩
    · rcases le_total cp cc with h | h
      · simpa [c₁, min_eq_left h] using he_ne_cp
      · simpa [c₁, min_eq_right h] using he_ne_cc
    · rcases le_total cp cc with h | h
      · simpa [c₂, max_eq_right h] using he_ne_cc
      · simpa [c₂, max_eq_left h] using he_ne_cp
  have hcov : ∀ idx, idx = qv ∨ idx = qv + 1 ∨ idx = c₁ ∨ idx = c₂ →
      idx = cc ∨ idx = qv ∨ idx = qv + 1 ∨ idx = pB ∨ idx = pB + 1 := by
    intro idx hf
    have hc12 : idx = c₁ ∨ idx = c₂ → idx = cp ∨ idx = cc := by
      rcases le_total cp cc with h | h
      · simp [c₁, c₂, min_eq_left h, max_eq_right h]
      · simp [c₁, c₂, min_eq_right h, max_eq_left h, or_comm]
    rcases hf with rfl | rfl | h1 | h2
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · rcases hc12 (.inl h1) with rfl | rfl
      · rcases hcp_pB with hp0 | hp1
        · exact .inr (.inr (.inr (.inl hp0)))
        · exact .inr (.inr (.inr (.inr hp1)))
      · exact .inl rfl
    · rcases hc12 (.inr h2) with rfl | rfl
      · rcases hcp_pB with hp0 | hp1
        · exact .inr (.inr (.inr (.inl hp0)))
        · exact .inr (.inr (.inr (.inr hp1)))
      · exact .inl rfl
  let C₀ : Finset (ZMod p) := Finset.univ.filter (fun q => d * q ∈ C)
  have hmem (q : ZMod p) : q ∈ C₀ ↔ d * q ∈ C := by simp [C₀]
  have hmulD (q r : ZMod p) : d * q = r ↔ q = r / d := by rw [eq_div_iff hd, mul_comm d q]
  have hpair_xy (q : ZMod p) :
      (q ≠ x / d ∧ q ≠ y / d) ↔ (q ≠ waleckiZMod p m qv ∧ q ≠ waleckiZMod p m (qv + 1)) := by
    rw [← hwx, ← hwy, ← hqw_eq]
    rcases le_total ix iy with h | h
    · simp [qv, qw, min_eq_left h, max_eq_right h]
    · simp [qv, qw, min_eq_right h, max_eq_left h, and_comm]
  have hpair_zw (q : ZMod p) :
      (q ≠ z / d ∧ q ≠ wStar / d) ↔ (q ≠ waleckiZMod p m c₁ ∧ q ≠ waleckiZMod p m c₂) := by
    rw [← hwcp, ← hwcc]
    rcases le_total cp cc with h | h
    · simp [c₁, c₂, min_eq_left h, max_eq_right h]
    · simp [c₁, c₂, min_eq_right h, max_eq_left h, and_comm]
  have hC₀ (q : ZMod p) :
      q ∈ C₀ ↔ q ≠ 0 ∧ q ≠ waleckiZMod p m qv ∧ q ≠ waleckiZMod p m (qv + 1) ∧
        q ≠ waleckiZMod p m c₁ ∧ q ≠ waleckiZMod p m c₂ := by
    rw [hmem, hC]
    simp only [Ne, hmulD, zero_div]
    constructor
    · rintro ⟨hq0, hqx, hqy, hqz, hqw⟩
      obtain ⟨h1, h2⟩ := (hpair_xy q).mp ⟨hqx, hqy⟩
      obtain ⟨h3, h4⟩ := (hpair_zw q).mp ⟨hqz, hqw⟩
      exact ⟨hq0, h1, h2, h3, h4⟩
    · rintro ⟨hq0, h1, h2, h3, h4⟩
      obtain ⟨hqx, hqy⟩ := (hpair_xy q).mpr ⟨h1, h2⟩
      obtain ⟨hqz, hqw⟩ := (hpair_zw q).mpr ⟨h3, h4⟩
      exact ⟨hq0, hqx, hqy, hqz, hqw⟩
  obtain ⟨l₀, hvalid₀⟩ := k5bWalk_even_nonseam hp hp_eq hm hcc he_lt hqv1 hqv2 hqv_odd
    hpB1 hpB2 hpB_ev hpB_ns hc1_lt hc2_lt hdisj1 hdisj2
    hcc_disj_q.1 hcc_disj_q.2 hcc_ne_pB0 hcc_ne_pB1 hpB_disj_q he_pB he_not_forb hcov C₀ hC₀
  exact ⟨l₀.map (fun q => d * q), scale_valid_ordering_k5d d hd hmem hvalid₀⟩

lemma k5d_three_branch {p m : ℕ} [Fact p.Prime] (hp : p.Prime)
    (hp_eq : p = 2 * m + 1) (hm : 5 ≤ m)
    (t₁ t₂ t₃ wStar : ZMod p)
    (ht1 : t₁ ≠ 0) (ht2 : t₂ ≠ 0) (ht3 : t₃ ≠ 0) (hw0 : wStar ≠ 0)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h1w : t₁ ≠ wStar)
    (h23 : t₂ ≠ t₃) (h2w : t₂ ≠ wStar) (h3w : t₃ ≠ wStar)
    (hs12 : t₁ + t₂ ≠ 0) (hs13 : t₁ + t₃ ≠ 0) (hs23 : t₂ + t₃ ≠ 0)
    (hw_ne_S : wStar ≠ t₁ + t₂ + t₃ + wStar)
    (hw_sub_not : wStar - (t₁ + t₂ + t₃ + wStar) ∉ ({t₁, t₂, t₃, wStar} : Finset (ZMod p)))
    (C : Finset (ZMod p))
    (hC : ∀ q, q ∈ C ↔ q ≠ 0 ∧ q ≠ t₁ ∧ q ≠ t₂ ∧ q ≠ t₃ ∧ q ≠ wStar) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  have h3ne0 : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact natCast_ne_zero_of_lt (by omega) (by omega)
  have hnot : wStar - (t₁ + t₂ + t₃ + wStar) ≠ t₁ ∧
      wStar - (t₁ + t₂ + t₃ + wStar) ≠ t₂ ∧
      wStar - (t₁ + t₂ + t₃ + wStar) ≠ t₃ ∧
      wStar - (t₁ + t₂ + t₃ + wStar) ≠ wStar := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_sub_not
    exact hw_sub_not
  rcases pigeonhole_three_avoid_two h3ne0 t₁ t₂ t₃ (t₁ + t₂ + t₃) h12 h13 h23 with
    ⟨hA, hD⟩ | ⟨hA, hD⟩ | ⟨hA, hD⟩
  · have hS_eq : t₂ + t₃ + t₁ + wStar = t₁ + t₂ + t₃ + wStar := by ring
    have hT_eq : t₂ + t₃ + t₁ = t₁ + t₂ + t₃ := by ring
    exact k5d_single_choice_solve hp hp_eq hm t₂ t₃ t₁ wStar ht2 ht3 ht1 hw0
      h23 h12.symm h2w h13.symm h3w h1w hs23
      (by rw [hS_eq]; exact hw_ne_S)
      (by rw [hS_eq]; exact ⟨hnot.2.1, hnot.2.2.1, hnot.1, hnot.2.2.2⟩)
      (by rw [hT_eq]; exact hA) (by rw [hT_eq]; exact hD) C
      (fun q => by
        rw [hC]
        exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, c, d, b, e⟩, fun ⟨a, c, d, b, e⟩ => ⟨a, b, c, d, e⟩⟩)
  · have hS_eq : t₁ + t₃ + t₂ + wStar = t₁ + t₂ + t₃ + wStar := by ring
    have hT_eq : t₁ + t₃ + t₂ = t₁ + t₂ + t₃ := by ring
    exact k5d_single_choice_solve hp hp_eq hm t₁ t₃ t₂ wStar ht1 ht3 ht2 hw0
      h13 h12 h1w h23.symm h3w h2w hs13
      (by rw [hS_eq]; exact hw_ne_S)
      (by rw [hS_eq]; exact ⟨hnot.1, hnot.2.2.1, hnot.2.1, hnot.2.2.2⟩)
      (by rw [hT_eq]; exact hA) (by rw [hT_eq]; exact hD) C
      (fun q => by
        rw [hC]
        exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, d, c, e⟩, fun ⟨a, b, d, c, e⟩ => ⟨a, b, c, d, e⟩⟩)
  · exact k5d_single_choice_solve hp hp_eq hm t₁ t₂ t₃ wStar ht1 ht2 ht3 hw0
      h12 h13 h1w h23 h2w h3w hs12 hw_ne_S hnot hA hD C hC

lemma val_ne_pred_of_add_one_ne_zero {p : ℕ} [NeZero p] (hp2 : 2 ≤ p)
    (x : ZMod p) (hx : x + 1 ≠ 0) : x.val ≠ p - 1 := by
  intro hv
  apply hx
  have h1 : x = ((p - 1 : ℕ) : ZMod p) := by rw [← ZMod.natCast_zmod_val x, hv]
  have h2 : ((p - 1 : ℕ) : ZMod p) + 1 = ((p : ℕ) : ZMod p) := by
    have hp_sub : (p - 1) + 1 = p := by omega
    calc ((p - 1 : ℕ) : ZMod p) + 1 = (((p - 1) + 1 : ℕ) : ZMod p) := by push_cast; ring
      _ = ((p : ℕ) : ZMod p) := by rw [hp_sub]
  rw [h1, h2, ZMod.natCast_self]

lemma add_eq_zero_of_val_add_eq {p : ℕ} [NeZero p] (x y : ZMod p) (h : x.val + y.val = p) :
    x + y = 0 := by
  calc x + y = (x.val : ZMod p) + (y.val : ZMod p) := by
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    _ = ((x.val + y.val : ℕ) : ZMod p) := by push_cast; ring
    _ = ((p : ℕ) : ZMod p) := by rw [h]
    _ = 0 := ZMod.natCast_self p

theorem erdos_475_k5d_general :
    ∀ (p : ℕ), p.Prime → ∀ (u v w : ZMod p),
      u ≠ 0 → v ≠ 0 → w ≠ 0 →
      u ≠ 1 → v ≠ 1 → w ≠ 1 →
      u ≠ v → u ≠ w → v ≠ w →
      ¬(u + 1 = 0 ∨ v + 1 = 0 ∨ w + 1 = 0 ∨ u + v = 0 ∨ u + w = 0 ∨ v + w = 0) →
      1 + u + v + w ≠ 0 →
      ∀ (C : Finset (ZMod p)),
        (∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v ∧ x ≠ w) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  intro p hp u v w hu0 hv0 hw0 hu1 hv1 hw1 huv huw hvw hno_anti hS C hC
  have hp2 : 2 ≤ p := hp.two_le
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨by omega⟩
  have hu1_sum : u + 1 ≠ 0 := fun h => hno_anti (.inl h)
  have hv1_sum : v + 1 ≠ 0 := fun h => hno_anti (.inr (.inl h))
  have hw1_sum : w + 1 ≠ 0 := fun h => hno_anti (.inr (.inr (.inl h)))
  have huv_sum : u + v ≠ 0 := fun h => hno_anti (.inr (.inr (.inr (.inl h))))
  have huw_sum : u + w ≠ 0 := fun h => hno_anti (.inr (.inr (.inr (.inr (.inl h)))))
  have hvw_sum : v + w ≠ 0 := fun h => hno_anti (.inr (.inr (.inr (.inr (.inr h)))))
  have hu_lt : u.val < p := ZMod.val_lt u
  have hv_lt : v.val < p := ZMod.val_lt v
  have hw_lt : w.val < p := ZMod.val_lt w
  have hu0_v : u.val ≠ 0 := fun h => hu0 (by rw [← ZMod.natCast_zmod_val u, h]; simp)
  have hv0_v : v.val ≠ 0 := fun h => hv0 (by rw [← ZMod.natCast_zmod_val v, h]; simp)
  have hw0_v : w.val ≠ 0 := fun h => hw0 (by rw [← ZMod.natCast_zmod_val w, h]; simp)
  have hu1_v : u.val ≠ 1 := fun h => hu1 (by rw [← ZMod.natCast_zmod_val u, h]; simp)
  have hv1_v : v.val ≠ 1 := fun h => hv1 (by rw [← ZMod.natCast_zmod_val v, h]; simp)
  have hw1_v : w.val ≠ 1 := fun h => hw1 (by rw [← ZMod.natCast_zmod_val w, h]; simp)
  have hu_np : u.val ≠ p - 1 := val_ne_pred_of_add_one_ne_zero hp2 u hu1_sum
  have hv_np : v.val ≠ p - 1 := val_ne_pred_of_add_one_ne_zero hp2 v hv1_sum
  have hw_np : w.val ≠ p - 1 := val_ne_pred_of_add_one_ne_zero hp2 w hw1_sum
  have huv_v : u.val ≠ v.val := fun h => huv (by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h])
  have huw_v : u.val ≠ w.val := fun h => huw (by rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val w, h])
  have hvw_v : v.val ≠ w.val := fun h => hvw (by rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val w, h])
  have hp6 : 6 ≤ p := by omega
  have hmod : p % 2 = 1 := by
    by_contra hne
    have h0 : p % 2 = 0 := by omega
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
  by_cases hp10 : p ≤ 10
  · rcases (by omega : p = 7 ∨ p = 9) with rfl | rfl
    · exfalso
      rcases (by omega : u.val + v.val = 7 ∨ u.val + w.val = 7 ∨ v.val + w.val = 7) with h7 | h7 | h7
      · exact huv_sum (add_eq_zero_of_val_add_eq u v h7)
      · exact huw_sum (add_eq_zero_of_val_add_eq u w h7)
      · exact hvw_sum (add_eq_zero_of_val_add_eq v w h7)
    · exfalso
      have hdvd3 : 3 ∣ (9 : ℕ) := by decide
      rcases hp.eq_one_or_self_of_dvd 3 hdvd3 with h | h <;> omega
  · have hp11 : 11 ≤ p := by omega
    obtain ⟨wStar, hwMem, hw_ne_S, hw_sub_not⟩ :=
      exists_good_leftover_k5d hp11 u v w hu0 hv0 hw0 hu1 hv1 hw1 huv huw hvw hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwMem
    have hnot : wStar - (1 + u + v + w) ≠ 1 ∧
        wStar - (1 + u + v + w) ≠ u ∧
        wStar - (1 + u + v + w) ≠ v ∧
        wStar - (1 + u + v + w) ≠ w := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_sub_not
      exact hw_sub_not
    rcases hwMem with hw_eq | hw_eq | hw_eq | hw_eq
    · rw [hw_eq] at hw_ne_S hnot
      have hS_eq : u + v + w + 1 = 1 + u + v + w := by ring
      exact k5d_three_branch hp (m := p / 2) (by omega) (by omega) u v w 1
        hu0 hv0 hw0 one_ne_zero huv huw hu1 hvw hv1 hw1 huv_sum huw_sum hvw_sum
        (by rw [hS_eq]; exact hw_ne_S)
        (by rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hnot.2.1, hnot.2.2.1, hnot.2.2.2, hnot.1⟩)
        C (fun q => by
          rw [hC]
          exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, c, d, e, b⟩, fun ⟨a, c, d, e, b⟩ => ⟨a, b, c, d, e⟩⟩)
    · rw [hw_eq] at hw_ne_S hnot
      have hS_eq : 1 + v + w + u = 1 + u + v + w := by ring
      exact k5d_three_branch hp (m := p / 2) (by omega) (by omega) 1 v w u
        one_ne_zero hv0 hw0 hu0 hv1.symm hw1.symm hu1.symm hvw huv.symm huw.symm
        (by rw [add_comm]; exact hv1_sum) (by rw [add_comm]; exact hw1_sum) hvw_sum
        (by rw [hS_eq]; exact hw_ne_S)
        (by rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hnot.1, hnot.2.2.1, hnot.2.2.2, hnot.2.1⟩)
        C (fun q => by
          rw [hC]
          exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, d, e, c⟩, fun ⟨a, b, d, e, c⟩ => ⟨a, b, c, d, e⟩⟩)
    · rw [hw_eq] at hw_ne_S hnot
      have hS_eq : 1 + u + w + v = 1 + u + v + w := by ring
      exact k5d_three_branch hp (m := p / 2) (by omega) (by omega) 1 u w v
        one_ne_zero hu0 hw0 hv0 hu1.symm hw1.symm hv1.symm huw huv hvw.symm
        (by rw [add_comm]; exact hu1_sum) (by rw [add_comm]; exact hw1_sum) huw_sum
        (by rw [hS_eq]; exact hw_ne_S)
        (by rw [hS_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hnot.1, hnot.2.1, hnot.2.2.2, hnot.2.2.1⟩)
        C (fun q => by
          rw [hC]
          exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, e, d⟩, fun ⟨a, b, c, e, d⟩ => ⟨a, b, c, d, e⟩⟩)
    · rw [hw_eq] at hw_ne_S hw_sub_not
      exact k5d_three_branch hp (m := p / 2) (by omega) (by omega) 1 u v w
        one_ne_zero hu0 hv0 hw0 hu1.symm hv1.symm hw1.symm huv huw hvw
        (by rw [add_comm]; exact hu1_sum) (by rw [add_comm]; exact hv1_sum) huv_sum
        hw_ne_S hw_sub_not C hC


theorem erdos_475_t_eq_p_sub_five :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 5 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  intro p hp A hcard hzero
  by_cases hp7 : p ≤ 7
  · obtain ⟨l, hl⟩ := Erdos475.erdos_475.variants.card_le_three A hzero (by omega)
    exact ⟨l, (Erdos475.validOrdering_iff_isValidOrdering A l).mp hl⟩
  · have hp11 : 11 ≤ p := by
      by_cases h11 : 11 ≤ p
      · exact h11
      · rcases (by omega : p = 8 ∨ p = 9 ∨ p = 10) with rfl | rfl | rfl
        · exact False.elim ((by decide : ¬ Nat.Prime 8) hp)
        · exact False.elim ((by decide : ¬ Nat.Prime 9) hp)
        · exact False.elim ((by decide : ¬ Nat.Prime 10) hp)
    by_cases hZA : A.sum id = 0 ∨ ∃ x : ZMod p, x ≠ 0 ∧ x ∉ A ∧ -x ∉ A
    · exact erdos_475_t_eq_p_sub_five_zerosum_or_antipodal p hp A hcard hzero hZA
    · let _ : Fact p.Prime := ⟨hp⟩
      let _ : NeZero p := ⟨hp.ne_zero⟩
      have hAsum_ne : A.sum id ≠ 0 := fun h => hZA (.inl h)
      have hNoAnti : ∀ x : ZMod p, x ≠ 0 → x ∉ A → -x ∈ A := by
        intro x hx0 hxA
        by_contra hnxA
        exact hZA (.inr ⟨x, hx0, hxA, hnxA⟩)
      have hmod : p % 2 = 1 := by
        by_contra hne
        have h0 : p % 2 = 0 := by omega
        have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
      let m := p / 2
      have hp_eq : p = 2 * m + 1 := by omega
      let B : Finset (ZMod p) := Finset.univ \ insert 0 A
      have hBcard : B.card = 4 := by
        unfold B
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hzero]
        omega
      obtain ⟨b, c, d, e, hbc, hbd, hbe, hcd, hce, hde, hB⟩ :=
        Finset.card_eq_four.mp hBcard
      have hmemB (x : ZMod p) : x ∈ B ↔ x ≠ 0 ∧ x ∉ A := by simp [B]
      have hbM : b ≠ 0 ∧ b ∉ A := (hmemB b).mp (by rw [hB]; simp)
      have hcM : c ≠ 0 ∧ c ∉ A := (hmemB c).mp (by rw [hB]; simp)
      have hdM : d ≠ 0 ∧ d ∉ A := (hmemB d).mp (by rw [hB]; simp)
      have heM : e ≠ 0 ∧ e ∉ A := (hmemB e).mp (by rw [hB]; simp)
      have hb : b ≠ 0 := hbM.1
      have hA (x : ZMod p) : x ∈ A ↔ x ≠ 0 ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
        have hx := hmemB x
        rw [hB] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        constructor
        · intro ha
          have hn : ¬ (x = b ∨ x = c ∨ x = d ∨ x = e) := fun h => (hx.mp h).2 ha
          refine ⟨fun h => hzero (h ▸ ha),
            fun h => hn (.inl h),
            fun h => hn (.inr (.inl h)),
            fun h => hn (.inr (.inr (.inl h))),
            fun h => hn (.inr (.inr (.inr h)))⟩
        · rintro ⟨hx0, hxb, hxc, hxd, hxe⟩
          by_contra ha
          rcases hx.mpr ⟨hx0, ha⟩ with rfl | rfl | rfl | rfl
          · exact hxb rfl
          · exact hxc rfl
          · exact hxd rfl
          · exact hxe rfl
      have hNoPairZero {q₁ q₂ : ZMod p} (hq1 : q₁ ≠ 0) (hq1A : q₁ ∉ A) (hq2A : q₂ ∉ A) :
          q₁ / b + q₂ / b ≠ 0 := by
        intro h0
        have hm0 := congrArg (fun z : ZMod p => z * b) h0
        simp only [add_mul, div_mul_cancel₀ _ hb, zero_mul] at hm0
        have hneg : q₂ = -q₁ := eq_neg_of_add_eq_zero_right hm0
        exact hq2A (hneg ▸ hNoAnti q₁ hq1 hq1A)
      have hNoAntiNorm :
          ¬(c / b + 1 = 0 ∨ d / b + 1 = 0 ∨ e / b + 1 = 0 ∨
            c / b + d / b = 0 ∨ c / b + e / b = 0 ∨ d / b + e / b = 0) := by
        have h1bb : (1 : ZMod p) = b / b := (div_self hb).symm
        rintro (h | h | h | h | h | h)
        · rw [h1bb] at h; exact hNoPairZero hcM.1 hcM.2 hbM.2 h
        · rw [h1bb] at h; exact hNoPairZero hdM.1 hdM.2 hbM.2 h
        · rw [h1bb] at h; exact hNoPairZero heM.1 heM.2 hbM.2 h
        · exact hNoPairZero hcM.1 hcM.2 hdM.2 h
        · exact hNoPairZero hcM.1 hcM.2 heM.2 h
        · exact hNoPairZero hdM.1 hdM.2 heM.2 h
      have hDisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        exact (Finset.mem_sdiff.mp hxB).2 (Finset.mem_insert_of_mem hxA)
      let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
      have hUnion : A ∪ B = U := by
        ext x
        simp only [U, B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase, not_or]
        by_cases hx0 : x = 0
        · subst hx0; simp [hzero]
        · by_cases hxA : x ∈ A <;> simp [hx0, hxA]
      have hU_sum : U.sum id = 0 := univ_erase_zero_sum_eq_zero hp_eq (by omega)
      have hB_sum : B.sum id = b + c + d + e := by
        rw [hB,
            Finset.sum_insert (by simp [hbc, hbd, hbe]),
            Finset.sum_insert (by simp [hcd, hce]),
            Finset.sum_insert (by simp [hde]),
            Finset.sum_singleton]
        simp only [id]; ring
      have hbcde_ne0 : b + c + d + e ≠ 0 := by
        intro h0
        have hu := Finset.sum_union hDisj (f := (id : ZMod p → ZMod p))
        rw [hUnion, hU_sum, hB_sum, h0, add_zero] at hu
        exact hAsum_ne hu.symm
      have hSNorm : 1 + c / b + d / b + e / b ≠ 0 := by
        intro h0
        have hm0 := congrArg (fun z : ZMod p => z * b) h0
        simp only [add_mul, one_mul, div_mul_cancel₀ _ hb, zero_mul] at hm0
        exact hbcde_ne0 hm0
      let C : Finset (ZMod p) := Finset.univ.filter (fun x => b * x ∈ A)
      have hmemC (x : ZMod p) : x ∈ C ↔ b * x ∈ A := by simp [C]
      have hmulB (x y : ZMod p) : b * x = y ↔ x = y / b := by rw [eq_div_iff hb, mul_comm b x]
      have hnorm (x : ZMod p) :
          x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ c / b ∧ x ≠ d / b ∧ x ≠ e / b := by
        rw [hmemC, hA]
        simp only [Ne, hmulB, zero_div, div_self hb]
      have hne1 {q : ZMod p} (hqb : b ≠ q) : q / b ≠ 1 := by
        intro h
        have he' := (div_eq_iff hb).mp h
        exact hqb (by simpa using he'.symm)
      have hne_div {q₁ q₂ : ZMod p} (hq : q₁ ≠ q₂) : q₁ / b ≠ q₂ / b := by
        intro h
        have h' := congrArg (fun z : ZMod p => z * b) h
        simp only [div_mul_cancel₀ _ hb] at h'
        exact hq h'
      obtain ⟨l₀, hvalid₀⟩ := erdos_475_k5d_general p hp (c / b) (d / b) (e / b)
        (div_ne_zero hcM.1 hb) (div_ne_zero hdM.1 hb) (div_ne_zero heM.1 hb)
        (hne1 hbc) (hne1 hbd) (hne1 hbe)
        (hne_div hcd) (hne_div hce) (hne_div hde)
        hNoAntiNorm hSNorm C hnorm
      exact ⟨l₀.map (fun x => b * x), scale_valid_ordering_k5d b hb hmemC hvalid₀⟩
