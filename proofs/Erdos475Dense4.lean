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
# All-Primes General Non-Zero-Sum Complement Valid Ordering (`t = p - 4`, Full All-Primes Theorem `erdos_475_t_eq_p_sub_four`)
-/

set_option maxHeartbeats 800000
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

lemma elemNat_last {m : ℕ} (hm : 2 ≤ m) : elemNat m (2 * m - 1) = 2 * m := by
  unfold elemNat
  dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma elemNat_adj_of_sum_two_mul_any {m ip iq : ℕ} (hm : 4 ≤ m)
    (hlt : ip < iq) (hq : iq < 2 * m)
    (hsum : elemNat m ip + elemNat m iq = 2 * m) :
    1 ≤ ip ∧ ip ≤ 2 * m - 3 ∧ ip % 2 = 1 ∧ iq = ip + 1 := by
  unfold elemNat at hsum
  dsimp only [] at hsum
  split_ifs at hsum <;> omega

lemma elemNat_odd_pair_sum {m k : ℕ} (hm : 4 ≤ m)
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
    rw [he1, he2, hd1]
    omega
  · have hd2 : (k + 1 - (2 * (m / 2) + 1)) / 2 = (k - (2 * (m / 2) + 1)) / 2 := by omega
    have he1 : elemNat m k =
        2 * m - 2 * (m - 1 - m / 2 - (k - (2 * (m / 2) + 1)) / 2) := by
      unfold elemNat; dsimp only []
      rw [if_neg (by omega), if_neg h1, if_pos (by omega), if_pos (by omega)]
    have he2 : elemNat m (k + 1) =
        2 * (m - 1 - m / 2 - (k + 1 - (2 * (m / 2) + 1)) / 2) := by
      unfold elemNat; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    rw [he1, he2, hd2]
    omega

lemma prefNat_lt {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m) :
    prefNat m n < 2 * m + 1 := by
  unfold prefNat
  dsimp only []
  split_ifs <;> omega

lemma prefNat_pos {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n) (hn2 : n < 2 * m) :
    1 ≤ prefNat m n := by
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

lemma prefNat_ne_add_one_of_far {m x w : ℕ} (hm : 4 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (hfar : x + 3 ≤ w ∨ w + 3 ≤ x) :
    prefNat m x ≠ prefNat m w + 1 := by
  intro heq
  unfold prefNat at heq
  dsimp only [] at heq
  split_ifs at heq <;> omega

lemma prefNat_ne_two_mul_of_lt {m w : ℕ} (hm : 4 ≤ m)
    (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m - 3) :
    prefNat m w ≠ 2 * m := by
  intro heq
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

def prefZMod (p m x : ℕ) : ZMod p :=
  ((prefNat m x : ℕ) : ZMod p)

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

lemma waleckiZMod_one {p m : ℕ} (hm : 2 ≤ m) : waleckiZMod p m 1 = 1 := by
  simp [waleckiZMod, elemNat_one hm]

lemma waleckiZMod_last_add_one {p m : ℕ} (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m) :
    waleckiZMod p m (2 * m - 1) + 1 = 0 := by
  have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by
    rw [← hp_eq]
    simp
  simpa [waleckiZMod, elemNat_last hm, Nat.cast_add, Nat.cast_one] using hc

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

lemma waleckiZMod_eq_sub {p m i : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) (hi : i < 2 * m) :
    waleckiZMod p m i = prefZMod p m (i + 1) - prefZMod p m i := by
  have h := prefNat_step_zmod hp_eq hm hi
  calc
    waleckiZMod p m i = (prefZMod p m i + waleckiZMod p m i) - prefZMod p m i := by ring
    _ = prefZMod p m (i + 1) - prefZMod p m i := by rw [h]

lemma prefZMod_zero (p m : ℕ) : prefZMod p m 0 = 0 := by
  have h0 : prefNat m 0 = 0 := by unfold prefNat; dsimp only []; rw [if_pos rfl]
  simp [prefZMod, h0]

lemma prefZMod_two_mul {p m : ℕ} (hm : 1 ≤ m) : prefZMod p m (2 * m) = 0 := by
  simp [prefZMod, prefNat_two_mul hm]

lemma prefZMod_ne_add_one_of_far {p m x w : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * m) (hw1 : 1 ≤ w) (hw2 : w ≤ 2 * m)
    (hfar : x + 3 ≤ w ∨ w + 3 ≤ x) :
    prefZMod p m x ≠ prefZMod p m w + 1 := by
  let _ : NeZero p := ⟨by omega⟩
  intro heq
  by_cases hw_max : prefNat m w = 2 * m
  · have hw1_zero : prefZMod p m w + 1 = 0 := by
      have hc : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
      simpa [prefZMod, hw_max, Nat.cast_add, Nat.cast_one] using hc
    rw [hw1_zero] at heq
    have hx_lt : prefNat m x < p := by have := prefNat_lt (by omega) hx1 hx2; omega
    have hv := congrArg ZMod.val heq
    have hx0 : prefNat m x = 0 := by
      simpa [prefZMod, ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt] using hv
    have hx_2m : x = 2 * m := by
      by_contra hne
      have hpos := prefNat_pos (by omega) hx1 (by omega : x < 2 * m)
      omega
    have hw_le : w ≤ 2 * m - 3 := by omega
    exact prefNat_ne_two_mul_of_lt hm hw1 hw_le hw_max
  · have hw_lt_2m : prefNat m w < 2 * m := by
      have := prefNat_lt (by omega) hw1 hw2; omega
    have hx_lt : prefNat m x < p := by have := prefNat_lt (by omega) hx1 hx2; omega
    let rhs : ℕ := prefNat m w + 1
    have hrhs_lt : rhs < p := by dsimp only [rhs]; omega
    have hc : ((prefNat m x : ℕ) : ZMod p) = ((rhs : ℕ) : ZMod p) := by
      dsimp only [rhs]
      simpa [prefZMod, Nat.cast_add, Nat.cast_one] using heq
    have hv := congrArg ZMod.val hc
    have hnat : prefNat m x = rhs := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hx_lt, Nat.mod_eq_of_lt hrhs_lt] using hv
    dsimp only [rhs] at hnat
    exact prefNat_ne_add_one_of_far hm hx1 hx2 hw1 hw2 hfar hnat

lemma prefZMod_pair_sub_eq_one {p m k : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 3)
    (hsum : elemNat m k + elemNat m (k + 1) = 2 * m) :
    prefZMod p m k - prefZMod p m (k + 2) = 1 := by
  have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  have hz : 1 + waleckiZMod p m k + waleckiZMod p m (k + 1) = 0 := by
    have hnat : 1 + elemNat m k + elemNat m (k + 1) = 2 * m + 1 := by omega
    have hc : ((1 + elemNat m k + elemNat m (k + 1) : ℕ) : ZMod p) = 0 := by
      rw [hnat]; exact hp0
    simpa [waleckiZMod, Nat.cast_add, Nat.cast_one, add_assoc] using hc
  rw [waleckiZMod_eq_sub hp_eq (by omega) (by omega : k < 2 * m),
      waleckiZMod_eq_sub hp_eq (by omega) (by omega : k + 1 < 2 * m)] at hz
  have hs : k + 1 + 1 = k + 2 := by omega
  rw [hs] at hz
  calc
    prefZMod p m k - prefZMod p m (k + 2)
        = 1 - (1 + (prefZMod p m (k + 1) - prefZMod p m k) +
            (prefZMod p m (k + 2) - prefZMod p m (k + 1))) := by ring
    _ = 1 - 0 := by rw [hz]
    _ = 1 := sub_zero 1

lemma two_ne_zero_zmod {p m : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m) :
    (2 : ZMod p) ≠ 0 := by
  let _ : NeZero p := ⟨by omega⟩
  intro h2
  let twoN : ℕ := 2
  have hc : ((twoN : ℕ) : ZMod p) = 0 := by dsimp only [twoN]; simpa using h2
  have hv := congrArg ZMod.val hc
  have hlt2 : twoN < p := by dsimp only [twoN]; omega
  have hval : twoN = 0 := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] using hv
  dsimp only [twoN] at hval
  omega

lemma prefZMod_odd_step2_ne_add_one {p m k : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * m - 3) (hodd : k % 2 = 1) :
    prefZMod p m (k + 2) ≠ prefZMod p m k + 1 := by
  intro heq
  have hpair := elemNat_odd_pair_sum hm hk1 hk2 hodd
  have hsub := prefZMod_pair_sub_eq_one hp_eq hm hk1 hk2 hpair
  have h2 : (2 : ZMod p) = 0 := by
    calc
      (2 : ZMod p) = 1 - (prefZMod p m k - (prefZMod p m k + 1)) := by ring
      _ = 1 - (prefZMod p m k - prefZMod p m (k + 2)) := by rw [← heq]
      _ = 1 - 1 := by rw [hsub]
      _ = 0 := sub_self 1
  exact two_ne_zero_zmod hp_eq hm h2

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

def waleckiList (p m : ℕ) : List (ZMod p) :=
  waleckiSeqAux (waleckiZMod p m) (2 * m) 0

lemma waleckiList_toFinset {p m : ℕ} [NeZero p] (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) :
    (waleckiList p m).toFinset = (Finset.univ : Finset (ZMod p)).erase 0 := by
  have hnodup : (waleckiList p m).Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    exact waleckiZMod_inj hp_eq hm (by omega) (by omega) hab
  have hlen : (waleckiList p m).length = 2 * m :=
    waleckiSeqAux_length (waleckiZMod p m) (2 * m) 0
  let U : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).erase 0
  have hCardU : U.card = 2 * m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hSub : (waleckiList p m).toFinset ⊆ U := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨j, hj, rfl⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 x).mp hx
    simp only [zero_add] at *
    exact Finset.mem_erase.mpr ⟨waleckiZMod_ne_zero hp_eq hm hj, Finset.mem_univ _⟩
  have hCardL : (waleckiList p m).toFinset.card = 2 * m := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  exact Finset.eq_of_subset_of_card_le hSub (by rw [hCardL, ← hCardU])

lemma card_complement_four (p : ℕ) (hp : p.Prime) (u v w : ZMod p)
    (hw0 : w ≠ 0) (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huw : u ≠ w) (hvw : v ≠ w) (huv : u ≠ v)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ w ∧ x ≠ u ∧ x ≠ v) :
    C.card = p - 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hB4 : ({0, w, u, v} : Finset (ZMod p)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hw0.symm, hu0.symm, hv0.symm]),
        Finset.card_insert_of_notMem (by simp [huw.symm, hvw.symm]),
        Finset.card_insert_of_notMem (by simp [huv]),
        Finset.card_singleton]
  have hEq : C = Finset.univ \ ({0, w, u, v} : Finset (ZMod p)) := by
    ext x
    simp only [hC, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hB4]

lemma zero_sum_nat_eq_two_mul_ge_one {p m e1 e2 : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (h1a : 1 ≤ e1) (h1b : e1 ≤ 2 * m - 1)
    (h2a : 1 ≤ e2) (h2b : e2 ≤ 2 * m - 1)
    (hcast : 1 + ((e1 : ℕ) : ZMod p) + ((e2 : ℕ) : ZMod p) = 0) :
    e1 + e2 = 2 * m := by
  let _ : NeZero p := ⟨by omega⟩
  let s : ℕ := 1 + e1 + e2
  have hc : ((s : ℕ) : ZMod p) = 0 := by
    dsimp only [s]
    simpa [Nat.cast_add, Nat.cast_one] using hcast
  have hv := congrArg ZMod.val hc
  have hmod : s % p = 0 := by
    simpa [ZMod.val_natCast] using hv
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  dsimp only [s] at hq
  by_cases hq0 : q = 0
  · subst hq0; omega
  · by_cases hq1 : q = 1
    · subst hq1; omega
    · have hq2 : 2 ≤ q := by omega
      have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
      omega

def h2cIdx (m p₁ p₂ p₃ k : ℕ) : ℕ :=
  let c₁ := p₂ - 1 - p₁
  let c₂ := c₁ + (2 * m - 1 - p₃)
  let c₃ := c₂ + p₁
  if k < c₁ then p₁ + 1 + k
  else if k < c₂ then p₃ + 1 + (k - c₁)
  else if k < c₃ then k - c₂
  else p₂ + 1 + (k - c₃)

def h2cPrefZMod (p m p₁ p₂ p₃ n : ℕ) : ZMod p :=
  let c₁ := p₂ - 1 - p₁
  let c₂ := c₁ + (2 * m - 1 - p₃)
  let c₃ := c₂ + p₁
  if n = 0 then 0
  else if n ≤ c₁ then
    prefZMod p m (p₁ + 1 + n) - prefZMod p m (p₁ + 1)
  else if n ≤ c₂ then
    prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
      prefZMod p m (p₃ + 1 + (n - c₁))
  else if n ≤ c₃ then
    prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
      prefZMod p m (n - c₂)
  else
    prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
      prefZMod p m p₁ - prefZMod p m (p₂ + 1) + prefZMod p m (p₂ + 1 + (n - c₃))

lemma h2cIdx_lt {m p₁ p₂ p₃ k : ℕ} (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m) (hk : k < 2 * m - 3) :
    h2cIdx m p₁ p₂ p₃ k < 2 * m := by
  unfold h2cIdx
  dsimp only []
  split_ifs <;> omega

lemma h2cIdx_inj {m p₁ p₂ p₃ k₁ k₂ : ℕ} (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m)
    (hk1 : k₁ < 2 * m - 3) (hk2 : k₂ < 2 * m - 3)
    (heq : h2cIdx m p₁ p₂ p₃ k₁ = h2cIdx m p₁ p₂ p₃ k₂) : k₁ = k₂ := by
  unfold h2cIdx at heq
  dsimp only [] at heq
  split_ifs at heq <;> omega

lemma h2cIdx_avoids {m p₁ p₂ p₃ k : ℕ} (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m) (hk : k < 2 * m - 3) :
    h2cIdx m p₁ p₂ p₃ k ≠ p₁ ∧ h2cIdx m p₁ p₂ p₃ k ≠ p₂ ∧ h2cIdx m p₁ p₂ p₃ k ≠ p₃ := by
  unfold h2cIdx
  dsimp only []
  split_ifs <;> omega

lemma h2cPrefZMod_at_c1 {p m p₁ p₂ p₃ : ℕ} (h12 : p₁ < p₂) :
    h2cPrefZMod p m p₁ p₂ p₃ (p₂ - 1 - p₁) =
      prefZMod p m p₂ - prefZMod p m (p₁ + 1) := by
  unfold h2cPrefZMod
  dsimp only []
  by_cases h0 : p₂ - 1 - p₁ = 0
  · have hp2 : p₂ = p₁ + 1 := by omega
    rw [if_pos h0, hp2]
    ring
  · rw [if_neg h0, if_pos (le_refl _)]
    have hs : p₁ + 1 + (p₂ - 1 - p₁) = p₂ := by omega
    rw [hs]

lemma h2cPrefZMod_at_c2 {p m p₁ p₂ p₃ : ℕ} (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h3 : p₃ < 2 * m) :
    h2cPrefZMod p m p₁ p₂ p₃ ((p₂ - 1 - p₁) + (2 * m - 1 - p₃)) =
      prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) := by
  by_cases heq : 2 * m - 1 - p₃ = 0
  · have hp3 : p₃ + 1 = 2 * m := by omega
    have hadd : (p₂ - 1 - p₁) + (2 * m - 1 - p₃) = p₂ - 1 - p₁ := by omega
    rw [hadd, h2cPrefZMod_at_c1 h12, hp3, prefZMod_two_mul (by omega)]
    ring
  · unfold h2cPrefZMod
    dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl _)]
    have hs : p₃ + 1 + ((p₂ - 1 - p₁) + (2 * m - 1 - p₃) - (p₂ - 1 - p₁)) = 2 * m := by omega
    rw [hs, prefZMod_two_mul (by omega)]
    ring

lemma h2cPrefZMod_at_c3 {p m p₁ p₂ p₃ : ℕ} (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h3 : p₃ < 2 * m) :
    h2cPrefZMod p m p₁ p₂ p₃ (((p₂ - 1 - p₁) + (2 * m - 1 - p₃)) + p₁) =
      prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) + prefZMod p m p₁ := by
  by_cases hp1 : p₁ = 0
  · subst hp1
    simp only [add_zero, prefZMod_zero]
    exact h2cPrefZMod_at_c2 hm h12 h3
  · unfold h2cPrefZMod
    dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (le_refl _)]
    have hs : ((p₂ - 1 - p₁) + (2 * m - 1 - p₃) + p₁) - ((p₂ - 1 - p₁) + (2 * m - 1 - p₃)) = p₁ := by
      omega
    rw [hs]

lemma h2cPrefZMod_step {p m p₁ p₂ p₃ k : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m) (hk : k < 2 * m - 3) :
    h2cPrefZMod p m p₁ p₂ p₃ k + waleckiZMod p m (h2cIdx m p₁ p₂ p₃ k) =
      h2cPrefZMod p m p₁ p₂ p₃ (k + 1) := by
  let c₁ := p₂ - 1 - p₁
  let c₂ := c₁ + (2 * m - 1 - p₃)
  let c₃ := c₂ + p₁
  by_cases hr1 : k < c₁
  · have hidx : h2cIdx m p₁ p₂ p₃ k = p₁ + 1 + k := by
      unfold h2cIdx; dsimp only []; rw [if_pos hr1]
    have hnxt : h2cPrefZMod p m p₁ p₂ p₃ (k + 1) =
        prefZMod p m (p₁ + 1 + k + 1) - prefZMod p m (p₁ + 1) := by
      unfold h2cPrefZMod; dsimp only []
      rw [if_neg (by omega), if_pos (by omega)]
      have hs : p₁ + 1 + (k + 1) = p₁ + 1 + k + 1 := by omega
      rw [hs]
    have hw := waleckiZMod_eq_sub hp_eq (by omega) (by omega : p₁ + 1 + k < 2 * m)
    have hcur : h2cPrefZMod p m p₁ p₂ p₃ k =
        prefZMod p m (p₁ + 1 + k) - prefZMod p m (p₁ + 1) := by
      by_cases hk0 : k = 0
      · subst hk0
        unfold h2cPrefZMod; dsimp only []; rw [if_pos rfl]; simp
      · unfold h2cPrefZMod; dsimp only []; rw [if_neg hk0, if_pos (by omega)]
    rw [hidx, hcur, hw, hnxt]
    ring
  · by_cases hr2 : k < c₂
    · have hidx : h2cIdx m p₁ p₂ p₃ k = p₃ + 1 + (k - c₁) := by
        unfold h2cIdx; dsimp only []; rw [if_neg hr1, if_pos hr2]
      have hnxt : h2cPrefZMod p m p₁ p₂ p₃ (k + 1) =
          prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
            prefZMod p m (p₃ + 1 + (k - c₁) + 1) := by
        unfold h2cPrefZMod; dsimp only []
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hs : p₃ + 1 + (k + 1 - c₁) = p₃ + 1 + (k - c₁) + 1 := by omega
        rw [hs]
      have hw := waleckiZMod_eq_sub hp_eq (by omega) (by omega : p₃ + 1 + (k - c₁) < 2 * m)
      have hcur : h2cPrefZMod p m p₁ p₂ p₃ k =
          prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
            prefZMod p m (p₃ + 1 + (k - c₁)) := by
        by_cases hkeq : k = c₁
        · rw [hkeq, Nat.sub_self, add_zero, h2cPrefZMod_at_c1 h12]; ring
        · unfold h2cPrefZMod; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hidx, hcur, hw, hnxt]
      ring
    · by_cases hr3 : k < c₃
      · have hidx : h2cIdx m p₁ p₂ p₃ k = k - c₂ := by
          unfold h2cIdx; dsimp only []; rw [if_neg hr1, if_neg hr2, if_pos hr3]
        have hnxt : h2cPrefZMod p m p₁ p₂ p₃ (k + 1) =
            prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
              prefZMod p m (k - c₂ + 1) := by
          unfold h2cPrefZMod; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have hs : k + 1 - c₂ = k - c₂ + 1 := by omega
          rw [hs]
        have hw := waleckiZMod_eq_sub hp_eq (by omega) (by omega : k - c₂ < 2 * m)
        have hcur : h2cPrefZMod p m p₁ p₂ p₃ k =
            prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
              prefZMod p m (k - c₂) := by
          by_cases hkeq : k = c₂
          · rw [hkeq, Nat.sub_self, prefZMod_zero, h2cPrefZMod_at_c2 hm h12 h3]; ring
          · unfold h2cPrefZMod; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [hidx, hcur, hw, hnxt]
        ring
      · have hidx : h2cIdx m p₁ p₂ p₃ k = p₂ + 1 + (k - c₃) := by
          unfold h2cIdx; dsimp only []; rw [if_neg hr1, if_neg hr2, if_neg hr3]
        have hnxt : h2cPrefZMod p m p₁ p₂ p₃ (k + 1) =
            prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
              prefZMod p m p₁ - prefZMod p m (p₂ + 1) + prefZMod p m (p₂ + 1 + (k - c₃) + 1) := by
          unfold h2cPrefZMod; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hs : p₂ + 1 + (k + 1 - c₃) = p₂ + 1 + (k - c₃) + 1 := by omega
          rw [hs]
        have hw := waleckiZMod_eq_sub hp_eq (by omega) (by omega : p₂ + 1 + (k - c₃) < 2 * m)
        have hcur : h2cPrefZMod p m p₁ p₂ p₃ k =
            prefZMod p m p₂ - prefZMod p m (p₁ + 1) - prefZMod p m (p₃ + 1) +
              prefZMod p m p₁ - prefZMod p m (p₂ + 1) + prefZMod p m (p₂ + 1 + (k - c₃)) := by
          by_cases hkeq : k = c₃
          · rw [hkeq, Nat.sub_self, add_zero, h2cPrefZMod_at_c3 hm h12 h3]; ring
          · unfold h2cPrefZMod; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hidx, hcur, hw, hnxt]
        ring

lemma h2cSeqAux_sum (p m p₁ p₂ p₃ n k : ℕ) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m) (hkn : k + n ≤ 2 * m - 3) :
    h2cPrefZMod p m p₁ p₂ p₃ k +
        (waleckiSeqAux (fun j => waleckiZMod p m (h2cIdx m p₁ p₂ p₃ j)) n k).sum =
      h2cPrefZMod p m p₁ p₂ p₃ (k + n) := by
  induction n generalizing k with
  | zero => simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    rw [← add_assoc, h2cPrefZMod_step hp_eq hm h12 h23 h3 (by omega), ih (k + 1) (by omega)]
    congr 1; omega

lemma h2cRevSeqAux_sum (p m p₁ p₂ p₃ n k : ℕ) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m) (hkn : k + n ≤ 2 * m - 3) :
    (h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) - h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - k)) +
        (waleckiSeqAux (fun j => waleckiZMod p m (h2cIdx m p₁ p₂ p₃ ((2 * m - 3) - 1 - j))) n k).sum =
      (h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) - h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - (k + n))) := by
  induction n generalizing k with
  | zero => simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    have hstep := h2cPrefZMod_step (p := p) hp_eq hm h12 h23 h3 (by omega : (2 * m - 3) - 1 - k < 2 * m - 3)
    have hs1 : (2 * m - 3) - 1 - k + 1 = (2 * m - 3) - k := by omega
    have hs2 : (2 * m - 3) - 1 - k = (2 * m - 3) - (k + 1) := by omega
    rw [hs1] at hstep
    rw [← add_assoc]
    have hrev2 :
        (h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) - h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - k)) +
            waleckiZMod p m (h2cIdx m p₁ p₂ p₃ ((2 * m - 3) - 1 - k)) =
          (h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) - h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - (k + 1))) := by
      rw [← hstep, ← hs2]
      ring
    rw [hrev2, ih (k + 1) (by omega)]
    have hs3 : (2 * m - 3) - (k + 1 + n) = (2 * m - 3) - (k + (n + 1)) := by omega
    rw [hs3]

lemma h2cBuild_fwd_valid (p m p₁ p₂ p₃ : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m)
    (hinj_int : ∀ n₁ n₂, 1 ≤ n₁ → n₁ ≤ 2 * m - 4 → 1 ≤ n₂ → n₂ ≤ 2 * m - 4 →
      h2cPrefZMod p m p₁ p₂ p₃ n₁ = h2cPrefZMod p m p₁ p₂ p₃ n₂ → n₁ = n₂)
    (hno_end : ∀ n, 1 ≤ n → n ≤ 2 * m - 4 →
      h2cPrefZMod p m p₁ p₂ p₃ n ≠ h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3))
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m p₁ ∧
      x ≠ waleckiZMod p m p₂ ∧ x ≠ waleckiZMod p m p₃) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let _ : NeZero p := ⟨by omega⟩
  let f : ℕ → ZMod p := fun k => waleckiZMod p m (h2cIdx m p₁ p₂ p₃ k)
  let l₀ := waleckiSeqAux f (2 * m - 3) 0
  have hnodup : l₀.Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    have hidx_eq := waleckiZMod_inj hp_eq (by omega)
      (h2cIdx_lt hm h12 h23 h3 (by omega))
      (h2cIdx_lt hm h12 h23 h3 (by omega)) hab
    exact h2cIdx_inj hm h12 h23 h3 (by omega) (by omega) hidx_eq
  have hlen : l₀.length = 2 * m - 3 := waleckiSeqAux_length f (2 * m - 3) 0
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk, rfl⟩ := (waleckiSeqAux_mem f (2 * m - 3) 0 x).mp hx
    simp only [zero_add] at *
    have hlt := h2cIdx_lt hm h12 h23 h3 hk
    obtain ⟨hav1, hav2, hav3⟩ := h2cIdx_avoids hm h12 h23 h3 hk
    rw [hC₀]
    exact ⟨waleckiZMod_ne_zero hp_eq (by omega) hlt,
      fun h => hav1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h),
      fun h => hav2 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h),
      fun h => hav3 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)⟩
  have hw1 : waleckiZMod p m p₁ ≠ 0 := waleckiZMod_ne_zero hp_eq (by omega) (by omega)
  have hw2 : waleckiZMod p m p₂ ≠ 0 := waleckiZMod_ne_zero hp_eq (by omega) (by omega)
  have hw3 : waleckiZMod p m p₃ ≠ 0 := waleckiZMod_ne_zero hp_eq (by omega) h3
  have hne12 : waleckiZMod p m p₂ ≠ waleckiZMod p m p₁ :=
    fun h => (by omega : p₂ ≠ p₁) (waleckiZMod_inj hp_eq (by omega) (by omega) (by omega) h)
  have hne13 : waleckiZMod p m p₃ ≠ waleckiZMod p m p₁ :=
    fun h => (by omega : p₃ ≠ p₁) (waleckiZMod_inj hp_eq (by omega) h3 (by omega) h)
  have hne23 : waleckiZMod p m p₂ ≠ waleckiZMod p m p₃ :=
    fun h => (by omega : p₂ ≠ p₃) (waleckiZMod_inj hp_eq (by omega) (by omega) h3 h)
  have hCardC₀ : C₀.card = 2 * m - 3 := by
    rw [card_complement_four p hp (waleckiZMod p m p₂) (waleckiZMod p m p₃) (waleckiZMod p m p₁)
      hw1 hw2 hw3 hne12 hne13 hne23 C₀ hC₀]
    omega
  have hCardL₀ : l₀.toFinset.card = 2 * m - 3 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hCardL₀, ← hCardC₀])
  refine ⟨l₀, hnodup, hEq, ?_⟩
  intro n₁ hn₁ n₂ hn₂ hsum
  rw [hlen] at hn₁ hn₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
  have hp0 : h2cPrefZMod p m p₁ p₂ p₃ 0 = 0 := by unfold h2cPrefZMod; dsimp only []; rw [if_pos rfl]
  have hs1 : (l₀.take n₁).sum = h2cPrefZMod p m p₁ p₂ p₃ n₁ := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take f (2 * m - 3) n₁ 0 h1b]
    simpa [hp0] using h2cSeqAux_sum p m p₁ p₂ p₃ n₁ 0 hp_eq hm h12 h23 h3 (by omega)
  have hs2 : (l₀.take n₂).sum = h2cPrefZMod p m p₁ p₂ p₃ n₂ := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take f (2 * m - 3) n₂ 0 h2b]
    simpa [hp0] using h2cSeqAux_sum p m p₁ p₂ p₃ n₂ 0 hp_eq hm h12 h23 h3 (by omega)
  rw [hs1, hs2] at hsum
  by_cases he1 : n₁ = 2 * m - 3
  · by_cases he2 : n₂ = 2 * m - 3
    · omega
    · exfalso
      exact hno_end n₂ h2a (by omega) (by rw [← hsum, he1])
  · by_cases he2 : n₂ = 2 * m - 3
    · exfalso
      exact hno_end n₁ h1a (by omega) (by rw [hsum, he2])
    · exact hinj_int n₁ n₂ h1a (by omega) h2a (by omega) hsum

lemma h2cBuild_rev_valid (p m p₁ p₂ p₃ : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h3 : p₃ < 2 * m)
    (hinj_int : ∀ n₁ n₂, 1 ≤ n₁ → n₁ ≤ 2 * m - 4 → 1 ≤ n₂ → n₂ ≤ 2 * m - 4 →
      h2cPrefZMod p m p₁ p₂ p₃ n₁ = h2cPrefZMod p m p₁ p₂ p₃ n₂ → n₁ = n₂)
    (hno_zero : ∀ n, 1 ≤ n → n ≤ 2 * m - 4 → h2cPrefZMod p m p₁ p₂ p₃ n ≠ 0)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m p₁ ∧
      x ≠ waleckiZMod p m p₂ ∧ x ≠ waleckiZMod p m p₃) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let _ : NeZero p := ⟨by omega⟩
  let fRev : ℕ → ZMod p := fun k => waleckiZMod p m (h2cIdx m p₁ p₂ p₃ ((2 * m - 3) - 1 - k))
  let l₀ := waleckiSeqAux fRev (2 * m - 3) 0
  have hnodup : l₀.Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    have hidx_eq := waleckiZMod_inj hp_eq (by omega)
      (h2cIdx_lt hm h12 h23 h3 (by omega))
      (h2cIdx_lt hm h12 h23 h3 (by omega)) hab
    have hrev_eq := h2cIdx_inj hm h12 h23 h3 (by omega) (by omega) hidx_eq
    omega
  have hlen : l₀.length = 2 * m - 3 := waleckiSeqAux_length fRev (2 * m - 3) 0
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk, rfl⟩ := (waleckiSeqAux_mem fRev (2 * m - 3) 0 x).mp hx
    simp only [zero_add] at *
    have hlt := h2cIdx_lt hm h12 h23 h3 (by omega : (2 * m - 3) - 1 - k < 2 * m - 3)
    obtain ⟨hav1, hav2, hav3⟩ := h2cIdx_avoids hm h12 h23 h3 (by omega : (2 * m - 3) - 1 - k < 2 * m - 3)
    rw [hC₀]
    exact ⟨waleckiZMod_ne_zero hp_eq (by omega) hlt,
      fun h => hav1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h),
      fun h => hav2 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h),
      fun h => hav3 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h)⟩
  have hw1 : waleckiZMod p m p₁ ≠ 0 := waleckiZMod_ne_zero hp_eq (by omega) (by omega)
  have hw2 : waleckiZMod p m p₂ ≠ 0 := waleckiZMod_ne_zero hp_eq (by omega) (by omega)
  have hw3 : waleckiZMod p m p₃ ≠ 0 := waleckiZMod_ne_zero hp_eq (by omega) h3
  have hne12 : waleckiZMod p m p₂ ≠ waleckiZMod p m p₁ :=
    fun h => (by omega : p₂ ≠ p₁) (waleckiZMod_inj hp_eq (by omega) (by omega) (by omega) h)
  have hne13 : waleckiZMod p m p₃ ≠ waleckiZMod p m p₁ :=
    fun h => (by omega : p₃ ≠ p₁) (waleckiZMod_inj hp_eq (by omega) h3 (by omega) h)
  have hne23 : waleckiZMod p m p₂ ≠ waleckiZMod p m p₃ :=
    fun h => (by omega : p₂ ≠ p₃) (waleckiZMod_inj hp_eq (by omega) (by omega) h3 h)
  have hCardC₀ : C₀.card = 2 * m - 3 := by
    rw [card_complement_four p hp (waleckiZMod p m p₂) (waleckiZMod p m p₃) (waleckiZMod p m p₁)
      hw1 hw2 hw3 hne12 hne13 hne23 C₀ hC₀]
    omega
  have hCardL₀ : l₀.toFinset.card = 2 * m - 3 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hCardL₀, ← hCardC₀])
  refine ⟨l₀, hnodup, hEq, ?_⟩
  intro r₁ hr₁ r₂ hr₂ hsum
  rw [hlen] at hr₁ hr₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hr₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hr₂
  have hs1 : (l₀.take r₁).sum =
      h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) - h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₁) := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take fRev (2 * m - 3) r₁ 0 h1b]
    have h := h2cRevSeqAux_sum p m p₁ p₂ p₃ r₁ 0 hp_eq hm h12 h23 h3 (by omega)
    simpa using h
  have hs2 : (l₀.take r₂).sum =
      h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) - h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₂) := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take fRev (2 * m - 3) r₂ 0 h2b]
    have h := h2cRevSeqAux_sum p m p₁ p₂ p₃ r₂ 0 hp_eq hm h12 h23 h3 (by omega)
    simpa using h
  rw [hs1, hs2] at hsum
  have hPeq :
      h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₁) =
        h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₂) := by
    calc
      h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₁)
          = h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) -
              (h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) -
                h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₁)) := by ring
      _ = h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) -
              (h2cPrefZMod p m p₁ p₂ p₃ (2 * m - 3) -
                h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₂)) := by rw [hsum]
      _ = h2cPrefZMod p m p₁ p₂ p₃ ((2 * m - 3) - r₂) := by ring
  have hp0 : h2cPrefZMod p m p₁ p₂ p₃ 0 = 0 := by unfold h2cPrefZMod; dsimp only []; rw [if_pos rfl]
  by_cases hm1 : (2 * m - 3) - r₁ = 0
  · by_cases hm2 : (2 * m - 3) - r₂ = 0
    · omega
    · exfalso
      rw [hm1, hp0] at hPeq
      exact hno_zero ((2 * m - 3) - r₂) (by omega) (by omega) hPeq.symm
  · by_cases hm2 : (2 * m - 3) - r₂ = 0
    · exfalso
      rw [hm2, hp0] at hPeq
      exact hno_zero ((2 * m - 3) - r₁) (by omega) (by omega) hPeq
    · have hmeq := hinj_int ((2 * m - 3) - r₁) ((2 * m - 3) - r₂)
        (by omega) (by omega) (by omega) (by omega) hPeq
      omega

lemma h2cLeft_U_end {p m iu ip : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hiu_lt : iu < ip) (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1) :
    h2cPrefZMod p m iu ip (ip + 1) (2 * m - 3) + prefZMod p m (iu + 1) =
      prefZMod p m (if iu = 0 then 2 * m else iu) + 1 := by
  have hc3 : ((ip - 1 - iu) + (2 * m - 1 - (ip + 1))) + iu = 2 * m - 3 := by omega
  have hat := h2cPrefZMod_at_c3 (p := p) (m := m) (p₁ := iu) (p₂ := ip) (p₃ := ip + 1)
    hm hiu_lt (by omega)
  rw [hc3] at hat
  have hpair := prefZMod_pair_sub_eq_one hp_eq hm hip1 hip2 (elemNat_odd_pair_sum hm hip1 hip2 hip_odd)
  have hs : ip + 1 + 1 = ip + 2 := by omega
  rw [hs] at hat
  have hbase : h2cPrefZMod p m iu ip (ip + 1) (2 * m - 3) + prefZMod p m (iu + 1) =
      prefZMod p m iu + 1 := by
    rw [hat]
    calc
      (prefZMod p m ip - prefZMod p m (iu + 1) - prefZMod p m (ip + 2) + prefZMod p m iu) +
          prefZMod p m (iu + 1)
          = prefZMod p m iu + (prefZMod p m ip - prefZMod p m (ip + 2)) := by ring
      _ = prefZMod p m iu + 1 := by rw [hpair]
  rw [hbase]
  by_cases h0 : iu = 0
  · subst h0
    rw [if_pos rfl, prefZMod_zero, prefZMod_two_mul (by omega)]
  · rw [if_neg h0]

lemma h2cLeft_U_classify {p m iu ip n : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hiu_lt : iu < ip) (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 4) :
    (n ≤ ip - 1 - iu ∧ iu + 2 ≤ iu + 1 + n ∧ iu + 1 + n ≤ ip ∧
      h2cPrefZMod p m iu ip (ip + 1) n + prefZMod p m (iu + 1) = prefZMod p m (iu + 1 + n)) ∨
    (ip - 1 - iu < n ∧ n ≤ 2 * m - 3 - iu ∧
      ip + 3 ≤ n + iu + 3 ∧ n + iu + 3 ≤ 2 * m ∧ (iu = 0 → n + iu + 3 ≤ 2 * m - 1) ∧
      h2cPrefZMod p m iu ip (ip + 1) n + prefZMod p m (iu + 1) = prefZMod p m (n + iu + 3) + 1) ∨
    (2 * m - 3 - iu < n ∧ 2 ≤ iu ∧
      1 ≤ n - (2 * m - 3 - iu) ∧ n - (2 * m - 3 - iu) ≤ iu - 1 ∧
      h2cPrefZMod p m iu ip (ip + 1) n + prefZMod p m (iu + 1) =
        prefZMod p m (n - (2 * m - 3 - iu)) + 1) := by
  have hpair := prefZMod_pair_sub_eq_one hp_eq hm hip1 hip2 (elemNat_odd_pair_sum hm hip1 hip2 hip_odd)
  by_cases c1 : n ≤ ip - 1 - iu
  · left
    refine ⟨c1, by omega, by omega, ?_⟩
    unfold h2cPrefZMod; dsimp only []
    rw [if_neg (by omega), if_pos c1]
    ring
  · by_cases c2 : n ≤ 2 * m - 3 - iu
    · right; left
      refine ⟨by omega, c2, by omega, by omega, fun h0 => by omega, ?_⟩
      unfold h2cPrefZMod; dsimp only []
      rw [if_neg (by omega), if_neg c1, if_pos (by omega)]
      have hs1 : ip + 1 + 1 = ip + 2 := by omega
      have hs2 : ip + 1 + 1 + (n - (ip - 1 - iu)) = n + iu + 3 := by omega
      rw [hs2, hs1]
      calc
        (prefZMod p m ip - prefZMod p m (iu + 1) - prefZMod p m (ip + 2) +
            prefZMod p m (n + iu + 3)) + prefZMod p m (iu + 1)
            = prefZMod p m (n + iu + 3) + (prefZMod p m ip - prefZMod p m (ip + 2)) := by ring
        _ = prefZMod p m (n + iu + 3) + 1 := by rw [hpair]
    · right; right
      refine ⟨by omega, by omega, by omega, by omega, ?_⟩
      unfold h2cPrefZMod; dsimp only []
      rw [if_neg (by omega), if_neg c1, if_neg (by omega), if_pos (by omega)]
      have hs1 : ip + 1 + 1 = ip + 2 := by omega
      have hs2 : n - ((ip - 1 - iu) + (2 * m - 1 - (ip + 1))) = n - (2 * m - 3 - iu) := by omega
      rw [hs2, hs1]
      calc
        (prefZMod p m ip - prefZMod p m (iu + 1) - prefZMod p m (ip + 2) +
            prefZMod p m (n - (2 * m - 3 - iu))) + prefZMod p m (iu + 1)
            = prefZMod p m (n - (2 * m - 3 - iu)) + (prefZMod p m ip - prefZMod p m (ip + 2)) := by ring
        _ = prefZMod p m (n - (2 * m - 3 - iu)) + 1 := by rw [hpair]

lemma h2cLeft_interior_inj {p m iu ip n₁ n₂ : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hiu_lt : iu < ip) (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m - 4) (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m - 4)
    (heq : h2cPrefZMod p m iu ip (ip + 1) n₁ = h2cPrefZMod p m iu ip (ip + 1) n₂) :
    n₁ = n₂ := by
  have hU : h2cPrefZMod p m iu ip (ip + 1) n₁ + prefZMod p m (iu + 1) =
      h2cPrefZMod p m iu ip (ip + 1) n₂ + prefZMod p m (iu + 1) := by rw [heq]
  rcases h2cLeft_U_classify hp_eq hm hiu_lt hip1 hip2 hip_odd h1a h1b with
      ⟨_, hx1a, hx1b, hU1⟩ | ⟨_, _, hw1a, hw1b, _, hU1⟩ | ⟨_, _, hw1a, hw1b, hU1⟩ <;>
    rcases h2cLeft_U_classify hp_eq hm hiu_lt hip1 hip2 hip_odd h2a h2b with
      ⟨_, hx2a, hx2b, hU2⟩ | ⟨_, _, hw2a, hw2b, _, hU2⟩ | ⟨_, _, hw2a, hw2b, hU2⟩
  · rw [hU1, hU2] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) hU
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) hU
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) hU.symm
  · rw [hU1, hU2] at hU
    have hS : prefZMod p m (n₁ + iu + 3) = prefZMod p m (n₂ + iu + 3) := add_right_cancel hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
    omega
  · rw [hU1, hU2] at hU
    have hS : prefZMod p m (n₁ + iu + 3) = prefZMod p m (n₂ - (2 * m - 3 - iu)) := add_right_cancel hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
    omega
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) hU.symm
  · rw [hU1, hU2] at hU
    have hS : prefZMod p m (n₁ - (2 * m - 3 - iu)) = prefZMod p m (n₂ + iu + 3) := add_right_cancel hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
    omega
  · rw [hU1, hU2] at hU
    have hS : prefZMod p m (n₁ - (2 * m - 3 - iu)) = prefZMod p m (n₂ - (2 * m - 3 - iu)) :=
      add_right_cancel hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
    omega

lemma h2cLeft_no_hit_end {p m iu ip n : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hiu_lt : iu < ip) (hiu_ne1 : iu ≠ 1) (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hcond : iu = 0 ∨ iu % 2 = 1) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 4) :
    h2cPrefZMod p m iu ip (ip + 1) n ≠ h2cPrefZMod p m iu ip (ip + 1) (2 * m - 3) := by
  intro heq
  have hU : h2cPrefZMod p m iu ip (ip + 1) n + prefZMod p m (iu + 1) =
      prefZMod p m (if iu = 0 then 2 * m else iu) + 1 := by
    rw [heq, h2cLeft_U_end hp_eq hm hiu_lt hip1 hip2 hip_odd]
  rcases h2cLeft_U_classify hp_eq hm hiu_lt hip1 hip2 hip_odd hn1 hn2 with
      ⟨_, hxa, hxb, hUn⟩ | ⟨_, _, hwa, hwb, hw0, hUn⟩ | ⟨_, hiu2, hwa, hwb, hUn⟩
  · rw [hUn] at hU
    by_cases h0 : iu = 0
    · rw [if_pos h0] at hU
      exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by omega)) hU
    · rw [if_neg h0] at hU
      have hodd_u : iu % 2 = 1 := hcond.resolve_left h0
      by_cases hfar : iu + 3 ≤ iu + 1 + n
      · exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
          (Or.inr hfar) hU
      · have hn_eq1 : iu + 1 + n = iu + 2 := by omega
        rw [hn_eq1] at hU
        exact prefZMod_odd_step2_ne_add_one hp_eq hm (by omega) (by omega) hodd_u hU
  · rw [hUn] at hU
    have hS := add_right_cancel hU
    by_cases h0 : iu = 0
    · rw [if_pos h0] at hS
      have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
      have := hw0 h0
      omega
    · rw [if_neg h0] at hS
      have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
      omega
  · rw [hUn] at hU
    rw [if_neg (by omega : iu ≠ 0)] at hU
    have hS := add_right_cancel hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
    omega

lemma h2cLeft_no_hit_zero {p m iu ip n : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hiu_lt : iu < ip) (hiu_ne1 : iu ≠ 1) (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hcond : ¬(iu = 0 ∨ iu % 2 = 1)) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 4) :
    h2cPrefZMod p m iu ip (ip + 1) n ≠ 0 := by
  intro heq
  have hU : h2cPrefZMod p m iu ip (ip + 1) n + prefZMod p m (iu + 1) = prefZMod p m (iu + 1) := by
    rw [heq, zero_add]
  have hiu_ge2 : 2 ≤ iu := by omega
  have hiu_even : iu % 2 = 0 := by omega
  rcases h2cLeft_U_classify hp_eq hm hiu_lt hip1 hip2 hip_odd hn1 hn2 with
      ⟨_, hxa, hxb, hUn⟩ | ⟨_, _, hwa, hwb, _, hUn⟩ | ⟨_, _, hwa, hwb, hUn⟩
  · rw [hUn] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hUn] at hU
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) hU.symm
  · rw [hUn] at hU
    by_cases hfar : (n - (2 * m - 3 - iu)) + 3 ≤ iu + 1
    · exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
        (Or.inr hfar) hU.symm
    · have hw_eq : n - (2 * m - 3 - iu) = iu - 1 := by omega
      have hk2 : (iu - 1) + 2 = iu + 1 := by omega
      rw [hw_eq, ← hk2] at hU
      exact prefZMod_odd_step2_ne_add_one hp_eq hm (by omega) (by omega) (by omega) hU.symm

lemma h2cRight_U_end {p m ip iu : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hiu1 : ip + 2 ≤ iu) (hiu2 : iu ≤ 2 * m - 1) :
    h2cPrefZMod p m ip (ip + 1) iu (2 * m - 3) + prefZMod p m (iu + 1) =
      prefZMod p m iu + 1 := by
  have hpair := prefZMod_pair_sub_eq_one hp_eq hm hip1 hip2 (elemNat_odd_pair_sum hm hip1 hip2 hip_odd)
  by_cases heq : iu = ip + 2
  · subst heq
    have hc3 : (((ip + 1 - 1 - ip) + (2 * m - 1 - (ip + 2))) + ip) = 2 * m - 3 := by omega
    have hat := h2cPrefZMod_at_c3 (p := p) (m := m) (p₁ := ip) (p₂ := ip + 1) (p₃ := ip + 2)
      hm (by omega) (by omega)
    rw [hc3] at hat
    rw [hat]
    calc
      (prefZMod p m (ip + 1) - prefZMod p m (ip + 1) - prefZMod p m (ip + 2 + 1) +
          prefZMod p m ip) + prefZMod p m (ip + 2 + 1)
          = prefZMod p m (ip + 2) + (prefZMod p m ip - prefZMod p m (ip + 2)) := by ring
      _ = prefZMod p m (ip + 2) + 1 := by rw [hpair]
  · unfold h2cPrefZMod; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hs1 : ip + 1 + 1 = ip + 2 := by omega
    have hs2 : ip + 1 + 1 + ((2 * m - 3) - (((ip + 1 - 1 - ip) + (2 * m - 1 - iu)) + ip)) = iu := by
      omega
    rw [hs2, hs1]
    calc
      (prefZMod p m (ip + 1) - prefZMod p m (ip + 1) - prefZMod p m (iu + 1) +
          prefZMod p m ip - prefZMod p m (ip + 2) + prefZMod p m iu) + prefZMod p m (iu + 1)
          = prefZMod p m iu + (prefZMod p m ip - prefZMod p m (ip + 2)) := by ring
      _ = prefZMod p m iu + 1 := by rw [hpair]

lemma h2cRight_U_classify {p m ip iu n : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hiu1 : ip + 2 ≤ iu) (hiu2 : iu ≤ 2 * m - 1)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 4) :
    (n ≤ 2 * m - 1 - iu ∧ iu + 2 ≤ iu + 1 + n ∧ iu + 1 + n ≤ 2 * m ∧
      h2cPrefZMod p m ip (ip + 1) iu n + prefZMod p m (iu + 1) = prefZMod p m (iu + 1 + n)) ∨
    (2 * m - 1 - iu < n ∧ n ≤ 2 * m - 1 - iu + ip ∧
      1 ≤ n - (2 * m - 1 - iu) ∧ n - (2 * m - 1 - iu) ≤ ip ∧
      (n - (2 * m - 1 - iu)) + 3 ≤ iu ∧
      h2cPrefZMod p m ip (ip + 1) iu n + prefZMod p m (iu + 1) =
        prefZMod p m (n - (2 * m - 1 - iu))) ∨
    (2 * m - 1 - iu + ip < n ∧
      ip + 3 ≤ ip + 2 + (n - (2 * m - 1 - iu + ip)) ∧
      ip + 2 + (n - (2 * m - 1 - iu + ip)) ≤ iu - 1 ∧
      h2cPrefZMod p m ip (ip + 1) iu n + prefZMod p m (iu + 1) =
        prefZMod p m (ip + 2 + (n - (2 * m - 1 - iu + ip))) + 1) := by
  have hpair := prefZMod_pair_sub_eq_one hp_eq hm hip1 hip2 (elemNat_odd_pair_sum hm hip1 hip2 hip_odd)
  by_cases c2 : n ≤ 2 * m - 1 - iu
  · left
    refine ⟨c2, by omega, by omega, ?_⟩
    unfold h2cPrefZMod; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have hs : iu + 1 + (n - (ip + 1 - 1 - ip)) = iu + 1 + n := by omega
    rw [hs]
    ring
  · by_cases c3 : n ≤ 2 * m - 1 - iu + ip
    · right; left
      refine ⟨by omega, c3, by omega, by omega, by omega, ?_⟩
      unfold h2cPrefZMod; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have hs : n - ((ip + 1 - 1 - ip) + (2 * m - 1 - iu)) = n - (2 * m - 1 - iu) := by omega
      rw [hs]
      ring
    · right; right
      refine ⟨by omega, by omega, by omega, ?_⟩
      unfold h2cPrefZMod; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hs1 : ip + 1 + 1 = ip + 2 := by omega
      have hs2 : ip + 1 + 1 + (n - (((ip + 1 - 1 - ip) + (2 * m - 1 - iu)) + ip)) =
          ip + 2 + (n - (2 * m - 1 - iu + ip)) := by omega
      rw [hs2, hs1]
      calc
        (prefZMod p m (ip + 1) - prefZMod p m (ip + 1) - prefZMod p m (iu + 1) +
            prefZMod p m ip - prefZMod p m (ip + 2) +
            prefZMod p m (ip + 2 + (n - (2 * m - 1 - iu + ip)))) + prefZMod p m (iu + 1)
            = prefZMod p m (ip + 2 + (n - (2 * m - 1 - iu + ip))) +
                (prefZMod p m ip - prefZMod p m (ip + 2)) := by ring
        _ = prefZMod p m (ip + 2 + (n - (2 * m - 1 - iu + ip))) + 1 := by rw [hpair]

lemma h2cRight_interior_inj {p m ip iu n₁ n₂ : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hiu1 : ip + 2 ≤ iu) (hiu2 : iu ≤ 2 * m - 1)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m - 4) (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m - 4)
    (heq : h2cPrefZMod p m ip (ip + 1) iu n₁ = h2cPrefZMod p m ip (ip + 1) iu n₂) :
    n₁ = n₂ := by
  have hU : h2cPrefZMod p m ip (ip + 1) iu n₁ + prefZMod p m (iu + 1) =
      h2cPrefZMod p m ip (ip + 1) iu n₂ + prefZMod p m (iu + 1) := by rw [heq]
  rcases h2cRight_U_classify hp_eq hm hip1 hip2 hip_odd hiu1 hiu2 h1a h1b with
      ⟨_, hx1a, hx1b, hU1⟩ | ⟨_, _, hx1a, hx1b, _, hU1⟩ | ⟨_, hw1a, hw1b, hU1⟩ <;>
    rcases h2cRight_U_classify hp_eq hm hip1 hip2 hip_odd hiu1 hiu2 h2a h2b with
      ⟨_, hx2a, hx2b, hU2⟩ | ⟨_, _, hx2a, hx2b, _, hU2⟩ | ⟨_, hw2a, hw2b, hU2⟩
  · rw [hU1, hU2] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hU1, hU2] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) hU
  · rw [hU1, hU2] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hU1, hU2] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) hU
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by omega)) hU.symm
  · rw [hU1, hU2] at hU
    exfalso
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) hU.symm
  · rw [hU1, hU2] at hU
    have hS := add_right_cancel hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
    omega

lemma h2cRight_no_hit_end {p m ip iu n : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hiu1 : ip + 2 ≤ iu) (hiu2 : iu ≤ 2 * m - 1) (hodd_u : iu % 2 = 1)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 4) :
    h2cPrefZMod p m ip (ip + 1) iu n ≠ h2cPrefZMod p m ip (ip + 1) iu (2 * m - 3) := by
  intro heq
  have hU : h2cPrefZMod p m ip (ip + 1) iu n + prefZMod p m (iu + 1) = prefZMod p m iu + 1 := by
    rw [heq, h2cRight_U_end hp_eq hm hip1 hip2 hip_odd hiu1 hiu2]
  rcases h2cRight_U_classify hp_eq hm hip1 hip2 hip_odd hiu1 hiu2 hn1 hn2 with
      ⟨_, hxa, hxb, hUn⟩ | ⟨_, _, hxa, hxb, hxfar, hUn⟩ | ⟨_, hwa, hwb, hUn⟩
  · rw [hUn] at hU
    by_cases hfar : iu + 3 ≤ iu + 1 + n
    · exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
        (Or.inr hfar) hU
    · have hxn : iu + 1 + n = iu + 2 := by omega
      rw [hxn] at hU
      exact prefZMod_odd_step2_ne_add_one hp_eq hm (by omega) (by omega) hodd_u hU
  · rw [hUn] at hU
    exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
      (Or.inl hxfar) hU
  · rw [hUn] at hU
    have hS := add_right_cancel hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hS
    omega

lemma h2cRight_no_hit_zero {p m ip iu n : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hip1 : 1 ≤ ip) (hip2 : ip ≤ 2 * m - 3) (hip_odd : ip % 2 = 1)
    (hiu1 : ip + 2 ≤ iu) (hiu2 : iu ≤ 2 * m - 1) (hnot_odd_u : ¬(iu % 2 = 1))
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 4) :
    h2cPrefZMod p m ip (ip + 1) iu n ≠ 0 := by
  intro heq
  have hU : h2cPrefZMod p m ip (ip + 1) iu n + prefZMod p m (iu + 1) = prefZMod p m (iu + 1) := by
    rw [heq, zero_add]
  have hiu_le : iu ≤ 2 * m - 2 := by omega
  rcases h2cRight_U_classify hp_eq hm hip1 hip2 hip_odd hiu1 hiu2 hn1 hn2 with
      ⟨_, hxa, hxb, hUn⟩ | ⟨_, _, hxa, hxb, _, hUn⟩ | ⟨_, hwa, hwb, hUn⟩
  · rw [hUn] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hUn] at hU
    have := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hU
    omega
  · rw [hUn] at hU
    by_cases hfar : (ip + 2 + (n - (2 * m - 1 - iu + ip))) + 3 ≤ iu + 1
    · exact prefZMod_ne_add_one_of_far hp_eq hm (by omega) (by omega) (by omega) (by omega)
        (Or.inr hfar) hU.symm
    · have hw_eq : ip + 2 + (n - (2 * m - 1 - iu + ip)) = iu - 1 := by omega
      have hk2 : (iu - 1) + 2 = iu + 1 := by omega
      rw [hw_eq, ← hk2] at hU
      exact prefZMod_odd_step2_ne_add_one hp_eq hm (by omega) (by omega) (by omega) hU.symm

lemma odd_prime_h2c_normalized (p m : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (x₁ xv xu : ZMod p)
    (hx1_0 : x₁ ≠ 0) (hxv_0 : xv ≠ 0) (hxu_0 : xu ≠ 0)
    (h1v : x₁ ≠ xv) (h1u : xu ≠ x₁) (hvu : xu ≠ xv)
    (hx1_n1 : x₁ + 1 ≠ 0) (hxv_n1 : xv + 1 ≠ 0) (hxu_1 : xu ≠ 1)
    (hx_pair : 1 + x₁ + xv = 0)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ x₁ ∧ x ≠ xv ∧ x ≠ xu) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hU := waleckiList_toFinset hp_eq (by omega)
  have hx1_mem : x₁ ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]; exact Finset.mem_erase.mpr ⟨hx1_0, Finset.mem_univ _⟩
  have hxv_mem : xv ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]; exact Finset.mem_erase.mpr ⟨hxv_0, Finset.mem_univ _⟩
  have hxu_mem : xu ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]; exact Finset.mem_erase.mpr ⟨hxu_0, Finset.mem_univ _⟩
  obtain ⟨i₁, hi1_lt, hi1_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 x₁).mp hx1_mem
  obtain ⟨iv, hiv_lt, hiv_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 xv).mp hxv_mem
  obtain ⟨iu, hiu_lt, hiu_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 xu).mp hxu_mem
  simp only [zero_add] at hi1_eq hiv_eq hiu_eq
  have hi1_ne_iv : i₁ ≠ iv := fun h => h1v (by rw [← hi1_eq, ← hiv_eq, h])
  have hiu_ne_i1 : iu ≠ i₁ := fun h => h1u (by rw [← hiu_eq, ← hi1_eq, h])
  have hiu_ne_iv : iu ≠ iv := fun h => hvu (by rw [← hiu_eq, ← hiv_eq, h])
  have hiu_ne1 : iu ≠ 1 := fun h => hxu_1 (by rw [← hiu_eq, h, waleckiZMod_one (by omega)])
  have hi1_ne_last : i₁ ≠ 2 * m - 1 :=
    fun h => hx1_n1 (by rw [← hi1_eq, h]; exact waleckiZMod_last_add_one hp_eq (by omega))
  have hiv_ne_last : iv ≠ 2 * m - 1 :=
    fun h => hxv_n1 (by rw [← hiv_eq, h]; exact waleckiZMod_last_add_one hp_eq (by omega))
  obtain ⟨he1_lo, he1_hi⟩ := elemNat_bounds (by omega) hi1_lt
  obtain ⟨hev_lo, hev_hi⟩ := elemNat_bounds (by omega) hiv_lt
  have he1_ne2m : elemNat m i₁ ≠ 2 * m := fun h =>
    hi1_ne_last (elemNat_inj (by omega) hi1_lt (by omega) (h.trans (elemNat_last (by omega)).symm))
  have hev_ne2m : elemNat m iv ≠ 2 * m := fun h =>
    hiv_ne_last (elemNat_inj (by omega) hiv_lt (by omega) (h.trans (elemNat_last (by omega)).symm))
  have hnat_sum : elemNat m i₁ + elemNat m iv = 2 * m := by
    apply zero_sum_nat_eq_two_mul_ge_one hp_eq hm he1_lo (by omega) hev_lo (by omega)
    have hzp := hx_pair
    rw [← hi1_eq, ← hiv_eq] at hzp
    exact hzp
  have hpair_ex : ∃ ip, 1 ≤ ip ∧ ip ≤ 2 * m - 3 ∧ ip % 2 = 1 ∧ iu ≠ ip ∧ iu ≠ ip + 1 ∧
      (∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m ip ∧
        x ≠ waleckiZMod p m (ip + 1) ∧ x ≠ waleckiZMod p m iu) := by
    by_cases hlt : i₁ < iv
    · obtain ⟨h1, h2, ho, hq⟩ := elemNat_adj_of_sum_two_mul_any hm hlt hiv_lt hnat_sum
      refine ⟨i₁, h1, h2, ho, hiu_ne_i1, by omega, fun x => ?_⟩
      rw [hC₀, ← hi1_eq, ← hiv_eq, ← hiu_eq, hq]
    · have hlt' : iv < i₁ := by omega
      have hnat_sum' : elemNat m iv + elemNat m i₁ = 2 * m := by omega
      obtain ⟨h1, h2, ho, hq⟩ := elemNat_adj_of_sum_two_mul_any hm hlt' hi1_lt hnat_sum'
      refine ⟨iv, h1, h2, ho, hiu_ne_iv, by omega, fun x => ?_⟩
      rw [hC₀, ← hi1_eq, ← hiv_eq, ← hiu_eq, hq]
      tauto
  obtain ⟨ip, hip1, hip2, hip_odd, hiu_ne_ip, hiu_ne_ip1, hC_ip⟩ := hpair_ex
  by_cases hleft : iu < ip
  · have hC_left (x : ZMod p) :
        x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ waleckiZMod p m iu ∧
          x ≠ waleckiZMod p m ip ∧ x ≠ waleckiZMod p m (ip + 1) := by
      rw [hC_ip]; tauto
    by_cases hcond : iu = 0 ∨ iu % 2 = 1
    · exact h2cBuild_fwd_valid p m iu ip (ip + 1) hp hp_eq hm hleft (by omega) (by omega)
        (fun n₁ n₂ h1a h1b h2a h2b heq =>
          h2cLeft_interior_inj hp_eq hm hleft hip1 hip2 hip_odd h1a h1b h2a h2b heq)
        (fun n hna hnb =>
          h2cLeft_no_hit_end hp_eq hm hleft hiu_ne1 hip1 hip2 hip_odd hcond hna hnb)
        C₀ hC_left
    · exact h2cBuild_rev_valid p m iu ip (ip + 1) hp hp_eq hm hleft (by omega) (by omega)
        (fun n₁ n₂ h1a h1b h2a h2b heq =>
          h2cLeft_interior_inj hp_eq hm hleft hip1 hip2 hip_odd h1a h1b h2a h2b heq)
        (fun n hna hnb =>
          h2cLeft_no_hit_zero hp_eq hm hleft hiu_ne1 hip1 hip2 hip_odd hcond hna hnb)
        C₀ hC_left
  · have hright : ip + 2 ≤ iu := by omega
    by_cases hodd_u : iu % 2 = 1
    · exact h2cBuild_fwd_valid p m ip (ip + 1) iu hp hp_eq hm (by omega) (by omega) hiu_lt
        (fun n₁ n₂ h1a h1b h2a h2b heq =>
          h2cRight_interior_inj hp_eq hm hip1 hip2 hip_odd hright (by omega) h1a h1b h2a h2b heq)
        (fun n hna hnb =>
          h2cRight_no_hit_end hp_eq hm hip1 hip2 hip_odd hright (by omega) hodd_u hna hnb)
        C₀ hC_ip
    · exact h2cBuild_rev_valid p m ip (ip + 1) iu hp hp_eq hm (by omega) (by omega) hiu_lt
        (fun n₁ n₂ h1a h1b h2a h2b heq =>
          h2cRight_interior_inj hp_eq hm hip1 hip2 hip_odd hright (by omega) h1a h1b h2a h2b heq)
        (fun n hna hnb =>
          h2cRight_no_hit_zero hp_eq hm hip1 hip2 hip_odd hright (by omega) hodd_u hna hnb)
        C₀ hC_ip

lemma odd_prime_h2c_scaled (p m : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (u v : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (hno_anti : ¬(u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0))
    (hsum_ne : 1 + u + v ≠ 0)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨by omega⟩
  let d : ZMod p := -(1 + v)
  have hd0 : d ≠ 0 := by
    intro h
    apply hno_anti
    right; left
    have h1v : 1 + v = 0 := neg_eq_zero.mp h
    calc
      v + 1 = 1 + v := add_comm v 1
      _ = 0 := h1v
  let x₁ : ZMod p := (1 : ZMod p) / d
  let xv : ZMod p := v / d
  let xu : ZMod p := u / d
  have hdx1 : d * x₁ = 1 := mul_div_cancel₀ 1 hd0
  have hdxv : d * xv = v := mul_div_cancel₀ v hd0
  have hdxu : d * xu = u := mul_div_cancel₀ u hd0
  have hx1_0 : x₁ ≠ 0 := div_ne_zero one_ne_zero hd0
  have hxv_0 : xv ≠ 0 := div_ne_zero hv0 hd0
  have hxu_0 : xu ≠ 0 := div_ne_zero hu0 hd0
  have h1v : x₁ ≠ xv := fun h => hv1 (by rw [← hdxv, ← h, hdx1])
  have h1u : xu ≠ x₁ := fun h => hu1 (by rw [← hdxu, h, hdx1])
  have hvu : xu ≠ xv := fun h => huv (by rw [← hdxu, ← hdxv, h])
  have hx1_n1 : x₁ + 1 ≠ 0 := by
    intro h
    apply hv0
    have hmul : d * (x₁ + 1) = 0 := by rw [h, mul_zero]
    have hv_eq : -v = d * (x₁ + 1) := by
      calc
        -v = 1 + d := by dsimp only [d]; ring
        _ = d * x₁ + d * 1 := by rw [hdx1, mul_one]
        _ = d * (x₁ + 1) := (mul_add d x₁ 1).symm
    exact neg_eq_zero.mp (hv_eq.trans hmul)
  have hxv_n1 : xv + 1 ≠ 0 := by
    intro h
    apply (one_ne_zero : (1 : ZMod p) ≠ 0)
    have hmul : d * (xv + 1) = 0 := by rw [h, mul_zero]
    have h1_eq : (-1 : ZMod p) = d * (xv + 1) := by
      calc
        (-1 : ZMod p) = v + d := by dsimp only [d]; ring
        _ = d * xv + d * 1 := by rw [hdxv, mul_one]
        _ = d * (xv + 1) := (mul_add d xv 1).symm
    exact neg_eq_zero.mp (h1_eq.trans hmul)
  have hxu_1 : xu ≠ 1 := by
    intro h
    apply hsum_ne
    have hu_d : u = d := by rw [← hdxu, h, mul_one]
    rw [hu_d]
    dsimp only [d]
    ring
  have hx_pair : 1 + x₁ + xv = 0 := by
    apply mul_left_cancel₀ hd0
    calc
      d * (1 + x₁ + xv) = d + d * x₁ + d * xv := by ring
      _ = d + 1 + v := by rw [hdx1, hdxv]
      _ = 0 := by dsimp only [d]; ring
      _ = d * 0 := (mul_zero d).symm
  let C₀ : Finset (ZMod p) := Finset.univ.filter (fun x => d * x ∈ C)
  have hC₀ (x : ZMod p) :
      x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ x₁ ∧ x ≠ xv ∧ x ≠ xu := by
    simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, hC]
    have hiff (y target : ZMod p) (ht : d * y = target) : d * x = target ↔ x = y := by
      rw [← ht]; exact mul_right_inj' hd0
    have h0 : d * x = 0 ↔ x = 0 := mul_eq_zero.trans (or_iff_right hd0)
    rw [Ne, Ne, Ne, Ne, h0, hiff x₁ 1 hdx1, hiff xu u hdxu, hiff xv v hdxv]
    tauto
  obtain ⟨l₀, hnodup, hset, hpref⟩ := odd_prime_h2c_normalized p m hp hp_eq hm
    x₁ xv xu hx1_0 hxv_0 hxu_0 h1v h1u hvu hx1_n1 hxv_n1 hxu_1 hx_pair C₀ hC₀
  have hinj : Function.Injective (fun x : ZMod p => d * x) := fun _ _ h => mul_left_cancel₀ hd0 h
  have hsum_mul (xs : List (ZMod p)) : (xs.map (fun x => d * x)).sum = d * xs.sum := by
    induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l₀.map (fun x => d * x), hnodup.map hinj, ?_, ?_⟩
  · ext y
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxC₀ : x ∈ C₀ := by rw [← hset, List.mem_toFinset]; exact hx
      simpa [C₀] using hxC₀
    · intro hy
      refine ⟨y / d, ?_, mul_div_cancel₀ y hd0⟩
      rw [← List.mem_toFinset, hset]
      simp [C₀, mul_div_cancel₀ y hd0, hy]
  · intro n₁ hn₁ n₂ hn₂ hs
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum_mul, hsum_mul] at hs
    exact hpref n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hd0 hs)

theorem erdos_475_h2c_general :
    ∀ (p : ℕ), p.Prime → ∀ (u v : ZMod p),
      u ≠ 0 → v ≠ 0 → u ≠ 1 → v ≠ 1 → u ≠ v →
      ¬(u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0) →
      1 + u + v ≠ 0 →
      ∀ (C : Finset (ZMod p)),
        (∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  intro p hp u v hu0 hv0 hu1 hv1 huv hno_anti hsum_ne C hC
  by_cases hp7 : p ≤ 7
  · have h0C : (0 : ZMod p) ∉ C := fun h0 => ((hC 0).mp h0).1 rfl
    have h1_ne0 : (1 : ZMod p) ≠ 0 := by
      let _ : Fact p.Prime := ⟨hp⟩
      exact one_ne_zero
    have hcardC := card_complement_four p hp u v 1 h1_ne0 hu0 hv0 hu1 hv1 huv C hC
    obtain ⟨l, hl⟩ := Erdos475.erdos_475.variants.card_le_three C h0C (by omega)
    exact ⟨l, (Erdos475.validOrdering_iff_isValidOrdering C l).mp hl⟩
  · have hmod : p % 2 = 1 := by
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    exact odd_prime_h2c_scaled p (p / 2) hp (by omega) (by omega) u v
      hu0 hv0 hu1 hv1 huv hno_anti hsum_ne C hC

lemma elemNat_mid {m : ℕ} (hm : 2 ≤ m) : elemNat m m = m + 1 := by
  unfold elemNat
  dsimp only []
  split_ifs <;> omega

lemma elemNat_mirror_of_sum_odd {m p₁ p₃ : ℕ} (hm : 4 ≤ m)
    (hlt : p₁ < p₃) (hp3 : p₃ < 2 * m) (hm1 : p₁ ≠ m) (hm3 : p₃ ≠ m)
    (hsum : elemNat m p₁ + elemNat m p₃ = 2 * m + 1) :
    1 ≤ p₁ ∧ p₁ ≤ m - 1 ∧ p₃ = 2 * m - p₁ := by
  unfold elemNat at hsum
  dsimp only [] at hsum
  split_ifs at hsum <;> omega

lemma prefNat_two {m : ℕ} (hm : 2 ≤ m) : prefNat m 2 = m + 1 := by
  unfold prefNat
  dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]

lemma prefNat_mirror_sum_even {m p₁ : ℕ} (hm : 4 ≤ m) (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (heven : p₁ % 2 = 0) :
    prefNat m (p₁ + 1) + prefNat m (2 * m - p₁ + 1) = m := by
  have h1 : prefNat m (p₁ + 1) = m - p₁ / 2 := by
    have hs1 : p₁ + 1 - 2 = p₁ - 1 := by omega
    have hpar1 : ¬ (p₁ - 1) % 2 = 0 := by omega
    unfold prefNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hs1, if_neg hpar1]
    omega
  have h2 : prefNat m (2 * m - p₁ + 1) = p₁ / 2 := by
    have hs2 : 2 * m - p₁ + 1 - (2 * (m / 2) + 2) = 2 * m - p₁ - 1 - 2 * (m / 2) := by omega
    have hpar2 : ¬ (2 * m - p₁ - 1 - 2 * (m / 2)) % 2 = 0 := by omega
    unfold prefNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hs2, if_neg hpar2]
    omega
  rw [h1, h2]
  omega

lemma prefNat_mirror_sum_odd_gt1 {m p₁ : ℕ} (hm : 4 ≤ m) (hp1a : 3 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hodd : ¬ p₁ % 2 = 0) :
    prefNat m (p₁ + 1) + prefNat m (2 * m - p₁ + 1) = (2 * m + 1) + (m + 1) := by
  have h1 : prefNat m (p₁ + 1) = m + 1 + p₁ / 2 := by
    have hs1 : p₁ + 1 - 2 = p₁ - 1 := by omega
    have hpar1 : (p₁ - 1) % 2 = 0 := by omega
    unfold prefNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), hs1, if_pos hpar1]
    omega
  have h2 : prefNat m (2 * m - p₁ + 1) = 2 * m + 1 - p₁ / 2 := by
    have hs2 : 2 * m - p₁ + 1 - (2 * (m / 2) + 2) = 2 * m - p₁ - 1 - 2 * (m / 2) := by omega
    have hpar2 : (2 * m - p₁ - 1 - 2 * (m / 2)) % 2 = 0 := by omega
    unfold prefNat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), hs2, if_pos hpar2]
    omega
  rw [h1, h2]
  omega

lemma prefNat_cross_no_hit_low {m p₁ x y : ℕ} (hm : 4 ≤ m) (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hx : (p₁ + 1 ≤ x ∧ x ≤ m - 1) ∨ (m + 1 ≤ x ∧ x ≤ 2 * m - 1 - p₁))
    (hy : (1 ≤ y ∧ y ≤ p₁) ∨ (2 * m + 2 - p₁ ≤ y ∧ y ≤ 2 * m)) :
    prefNat m x + prefNat m y ≠ m + p₁ % 2 := by
  intro heq
  unfold prefNat at heq
  dsimp only [] at heq
  split_ifs at heq <;> omega

lemma prefNat_cross_no_hit_high {m p₁ x y : ℕ} (hm : 4 ≤ m) (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hx : (p₁ + 1 ≤ x ∧ x ≤ m - 1) ∨ (m + 1 ≤ x ∧ x ≤ 2 * m - 1 - p₁))
    (hy : (1 ≤ y ∧ y ≤ p₁) ∨ (2 * m + 2 - p₁ ≤ y ∧ y ≤ 2 * m)) :
    prefNat m x + prefNat m y ≠ (2 * m + 1) + (m + p₁ % 2) := by
  intro heq
  unfold prefNat at heq
  dsimp only [] at heq
  split_ifs at heq <;> omega

lemma waleckiZMod_mid {p m : ℕ} (hm : 2 ≤ m) :
    waleckiZMod p m m = ((m + 1 : ℕ) : ZMod p) := by
  simp [waleckiZMod, elemNat_mid hm]

lemma prefZMod_mirror_sum {p m p₁ : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1) :
    prefZMod p m (p₁ + 1) + prefZMod p m (2 * m - p₁ + 1) = ((m + p₁ % 2 : ℕ) : ZMod p) := by
  by_cases hev : p₁ % 2 = 0
  · have hnat := prefNat_mirror_sum_even hm hp1a hp1b hev
    have hc := congrArg (fun k : ℕ => (k : ZMod p)) hnat
    simpa [prefZMod, hev, Nat.cast_add] using hc
  · by_cases hp1_one : p₁ = 1
    · subst hp1_one
      have hsub : 2 * m - 1 + 1 = 2 * m := by omega
      rw [hsub, prefZMod_two_mul (by omega)]
      have h2 : prefNat m 2 = m + 1 := prefNat_two (by omega)
      simp [prefZMod, h2]
    · have hp3 : 3 ≤ p₁ := by omega
      have hodd1 : p₁ % 2 = 1 := by omega
      have hnat := prefNat_mirror_sum_odd_gt1 hm hp3 hp1b hev
      have hnat' : prefNat m (p₁ + 1) + prefNat m (2 * m - p₁ + 1) = p + (m + 1) := by omega
      have hc := congrArg (fun k : ℕ => (k : ZMod p)) hnat'
      simpa [prefZMod, hodd1, Nat.cast_add] using hc

lemma prefZMod_cross_ne {p m p₁ x y : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hx : (p₁ + 1 ≤ x ∧ x ≤ m - 1) ∨ (m + 1 ≤ x ∧ x ≤ 2 * m - 1 - p₁))
    (hy : (1 ≤ y ∧ y ≤ p₁) ∨ (2 * m + 2 - p₁ ≤ y ∧ y ≤ 2 * m)) :
    prefZMod p m x + prefZMod p m y ≠ ((m + p₁ % 2 : ℕ) : ZMod p) := by
  let _ : NeZero p := ⟨by omega⟩
  intro heq
  have hx_lt : prefNat m x < p := by
    have := prefNat_lt (by omega) (by omega : 1 ≤ x) (by omega : x ≤ 2 * m); omega
  have hy_lt : prefNat m y < p := by
    have := prefNat_lt (by omega) (by omega : 1 ≤ y) (by omega : y ≤ 2 * m); omega
  have hm_lt : m + p₁ % 2 < p := by omega
  let s : ℕ := prefNat m x + prefNat m y
  let r : ℕ := m + p₁ % 2
  have hr_lt : r < p := hm_lt
  have hc : ((s : ℕ) : ZMod p) = ((r : ℕ) : ZMod p) := by
    dsimp only [s, r]
    simpa [prefZMod, Nat.cast_add] using heq
  have hv := congrArg ZMod.val hc
  have hmod : s % p = r := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt] using hv
  by_cases hlt_p : s < p
  · have hs_eq : s = r := by
      have hm_s : s % p = s := Nat.mod_eq_of_lt hlt_p
      omega
    exact prefNat_cross_no_hit_low hm hp1a hp1b hx hy hs_eq
  · have hge_p : p ≤ s := by omega
    have hlt_2p : s - p < p := by dsimp only [s]; omega
    have hsub_mod : (s - p) % p = s % p := by
      have hsp : s = (s - p) + p := by omega
      conv_rhs => rw [hsp, Nat.add_mod_right]
    have hsr : s - p = r := by
      rw [Nat.mod_eq_of_lt hlt_2p] at hsub_mod
      omega
    have hs_hi : prefNat m x + prefNat m y = (2 * m + 1) + (m + p₁ % 2) := by
      dsimp only [s, r] at hsr hge_p
      omega
    exact prefNat_cross_no_hit_high hm hp1a hp1b hx hy hs_hi

lemma opp_sum_nat_eq_odd {p m e1 e2 : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (he1a : 1 ≤ e1) (he1b : e1 ≤ 2 * m)
    (he2a : 1 ≤ e2) (he2b : e2 ≤ 2 * m)
    (hcast : ((e1 : ℕ) : ZMod p) + ((e2 : ℕ) : ZMod p) = 0) :
    e1 + e2 = 2 * m + 1 := by
  let _ : NeZero p := ⟨by omega⟩
  let s : ℕ := e1 + e2
  have hc : ((s : ℕ) : ZMod p) = 0 := by
    dsimp only [s]
    simpa [Nat.cast_add] using hcast
  have hv := congrArg ZMod.val hc
  have hmod : s % p = 0 := by
    simpa [ZMod.val_natCast] using hv
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  dsimp only [s] at hq
  by_cases hq0 : q = 0
  · subst hq0; omega
  · by_cases hq1 : q = 1
    · subst hq1; omega
    · have hq2 : 2 ≤ q := by omega
      have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
      omega

def h2aIdx (m p₁ k : ℕ) : ℕ :=
  if k < m - 1 - p₁ then m - 1 - k
  else if k < m - 2 then m + 2 + k
  else if k < m - 2 + p₁ then k - (m - 2)
  else 3 * m - 3 - k

def h2aPrefZMod (p m p₁ n : ℕ) : ZMod p :=
  if n = 0 then 0
  else if n ≤ m - 1 - p₁ then
    prefZMod p m m - prefZMod p m (m - n)
  else if n ≤ m - 2 then
    prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) + prefZMod p m (m + 2 + n)
  else if n ≤ m - 2 + p₁ then
    prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) + prefZMod p m (n - (m - 2))
  else
    prefZMod p m m - prefZMod p m (3 * m - 2 - n)

lemma h2aIdx_lt {m p₁ k : ℕ} (hm : 4 ≤ m) (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hk : k < 2 * m - 3) : h2aIdx m p₁ k < 2 * m := by
  unfold h2aIdx
  split_ifs <;> omega

lemma h2aIdx_inj {m p₁ k₁ k₂ : ℕ} (hm : 4 ≤ m) (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hk1 : k₁ < 2 * m - 3) (hk2 : k₂ < 2 * m - 3)
    (heq : h2aIdx m p₁ k₁ = h2aIdx m p₁ k₂) : k₁ = k₂ := by
  unfold h2aIdx at heq
  split_ifs at heq <;> omega

lemma h2aIdx_avoids {m p₁ k : ℕ} (hm : 4 ≤ m) (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hk : k < 2 * m - 3) :
    h2aIdx m p₁ k ≠ m ∧ h2aIdx m p₁ k ≠ p₁ ∧ h2aIdx m p₁ k ≠ 2 * m - p₁ := by
  unfold h2aIdx
  split_ifs <;> omega

lemma h2aPrefZMod_step {p m p₁ k : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hmir : elemNat m p₁ + elemNat m (2 * m - p₁) = 2 * m + 1)
    (hk : k < 2 * m - 3) :
    h2aPrefZMod p m p₁ k + waleckiZMod p m (h2aIdx m p₁ k) = h2aPrefZMod p m p₁ (k + 1) := by
  by_cases hr1 : k < m - 1 - p₁
  · have hidx : h2aIdx m p₁ k = m - 1 - k := by unfold h2aIdx; rw [if_pos hr1]
    have hnxt : h2aPrefZMod p m p₁ (k + 1) = prefZMod p m m - prefZMod p m (m - 1 - k) := by
      unfold h2aPrefZMod
      rw [if_neg (by omega), if_pos (by omega)]
      have hs : m - (k + 1) = m - 1 - k := by omega
      rw [hs]
    have hw : waleckiZMod p m (m - 1 - k) = prefZMod p m (m - k) - prefZMod p m (m - 1 - k) := by
      rw [waleckiZMod_eq_sub hp_eq (by omega) (by omega : m - 1 - k < 2 * m)]
      have hs : m - 1 - k + 1 = m - k := by omega
      rw [hs]
    have hcur : h2aPrefZMod p m p₁ k = prefZMod p m m - prefZMod p m (m - k) := by
      by_cases hk0 : k = 0
      · subst hk0
        unfold h2aPrefZMod
        rw [if_pos rfl]
        simp
      · unfold h2aPrefZMod
        rw [if_neg hk0, if_pos (by omega)]
    rw [hidx, hcur, hw, hnxt]
    ring
  · by_cases hr2 : k < m - 2
    · have hidx : h2aIdx m p₁ k = m + 2 + k := by
        unfold h2aIdx; rw [if_neg hr1, if_pos hr2]
      have hnxt : h2aPrefZMod p m p₁ (k + 1) =
          prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) +
            prefZMod p m (m + 2 + k + 1) := by
        unfold h2aPrefZMod
        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hs : m + 2 + (k + 1) = m + 2 + k + 1 := by omega
        rw [hs]
      have hw : waleckiZMod p m (m + 2 + k) =
          prefZMod p m (m + 2 + k + 1) - prefZMod p m (m + 2 + k) :=
        waleckiZMod_eq_sub hp_eq (by omega) (by omega : m + 2 + k < 2 * m)
      have hcur : h2aPrefZMod p m p₁ k =
          prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) +
            prefZMod p m (m + 2 + k) := by
        by_cases hkeq : k = m - 1 - p₁
        · have hm2k : m + 2 + k = 2 * m - p₁ + 1 := by omega
          by_cases hk0 : k = 0
          · have hp1m : p₁ + 1 = m := by omega
            unfold h2aPrefZMod
            rw [if_pos hk0, hm2k, hp1m]
            ring
          · have hmk : m - k = p₁ + 1 := by omega
            unfold h2aPrefZMod
            rw [if_neg hk0, if_pos (by omega), hmk, hm2k]
            ring
        · unfold h2aPrefZMod
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hidx, hcur, hw, hnxt]
      ring
    · by_cases hr3 : k < m - 2 + p₁
      · have hidx : h2aIdx m p₁ k = k - (m - 2) := by
          unfold h2aIdx; rw [if_neg hr1, if_neg hr2, if_pos hr3]
        have hnxt : h2aPrefZMod p m p₁ (k + 1) =
            prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) +
              prefZMod p m (k - (m - 2) + 1) := by
          unfold h2aPrefZMod
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          have hs : k + 1 - (m - 2) = k - (m - 2) + 1 := by omega
          rw [hs]
        have hw : waleckiZMod p m (k - (m - 2)) =
            prefZMod p m (k - (m - 2) + 1) - prefZMod p m (k - (m - 2)) :=
          waleckiZMod_eq_sub hp_eq (by omega) (by omega : k - (m - 2) < 2 * m)
        have hcur : h2aPrefZMod p m p₁ k =
            prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) +
              prefZMod p m (k - (m - 2)) := by
          by_cases hkeq : k = m - 2
          · subst hkeq
            have hsub0 : m - 2 - (m - 2) = 0 := by omega
            rw [hsub0, prefZMod_zero]
            by_cases hp1_1 : p₁ = 1
            · subst hp1_1
              unfold h2aPrefZMod
              rw [if_neg (by omega), if_pos (by omega)]
              have hm2 : m - (m - 2) = 2 := by omega
              have h2m : 2 * m - 1 + 1 = 2 * m := by omega
              rw [hm2, h2m, prefZMod_two_mul (by omega)]
              ring
            · unfold h2aPrefZMod
              rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
              have hm2m : m + 2 + (m - 2) = 2 * m := by omega
              rw [hm2m, prefZMod_two_mul (by omega)]
          · unfold h2aPrefZMod
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        rw [hidx, hcur, hw, hnxt]
        ring
      · have hidx : h2aIdx m p₁ k = 3 * m - 3 - k := by
          unfold h2aIdx; rw [if_neg hr1, if_neg hr2, if_neg hr3]
        have hnxt : h2aPrefZMod p m p₁ (k + 1) =
            prefZMod p m m - prefZMod p m (3 * m - 3 - k) := by
          unfold h2aPrefZMod
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          have hs : 3 * m - 2 - (k + 1) = 3 * m - 3 - k := by omega
          rw [hs]
        have hw : waleckiZMod p m (3 * m - 3 - k) =
            prefZMod p m (3 * m - 2 - k) - prefZMod p m (3 * m - 3 - k) := by
          rw [waleckiZMod_eq_sub hp_eq (by omega) (by omega : 3 * m - 3 - k < 2 * m)]
          have hs : 3 * m - 3 - k + 1 = 3 * m - 2 - k := by omega
          rw [hs]
        have hcur : h2aPrefZMod p m p₁ k = prefZMod p m m - prefZMod p m (3 * m - 2 - k) := by
          by_cases hkeq : k = m - 2 + p₁
          · subst hkeq
            unfold h2aPrefZMod
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have hs1 : m - 2 + p₁ - (m - 2) = p₁ := by omega
            have hs2 : 3 * m - 2 - (m - 2 + p₁) = 2 * m - p₁ := by omega
            rw [hs1, hs2]
            have hz0 : waleckiZMod p m p₁ + waleckiZMod p m (2 * m - p₁) = 0 := by
              have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
              have hc : ((elemNat m p₁ + elemNat m (2 * m - p₁) : ℕ) : ZMod p) = 0 := by
                rw [hmir]; exact hp0
              simpa [waleckiZMod, Nat.cast_add] using hc
            rw [waleckiZMod_eq_sub hp_eq (by omega) (by omega : p₁ < 2 * m),
                waleckiZMod_eq_sub hp_eq (by omega) (by omega : 2 * m - p₁ < 2 * m)] at hz0
            calc
              prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) + prefZMod p m p₁
                  = (prefZMod p m m - prefZMod p m (2 * m - p₁)) -
                      ((prefZMod p m (p₁ + 1) - prefZMod p m p₁) +
                        (prefZMod p m (2 * m - p₁ + 1) - prefZMod p m (2 * m - p₁))) := by ring
              _ = (prefZMod p m m - prefZMod p m (2 * m - p₁)) - 0 := by rw [hz0]
              _ = prefZMod p m m - prefZMod p m (2 * m - p₁) := sub_zero _
          · unfold h2aPrefZMod
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hidx, hcur, hw, hnxt]
        ring

lemma h2aPrefZMod_classify {p m p₁ n : ℕ} (hm : 4 ≤ m)
    (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 3) :
    (∃ x, ((n ≤ m - 1 - p₁ ∧ x = m - n) ∨ (m - 1 + p₁ ≤ n ∧ x = 3 * m - 2 - n)) ∧
      ((p₁ + 1 ≤ x ∧ x ≤ m - 1) ∨ (m + 1 ≤ x ∧ x ≤ 2 * m - 1 - p₁)) ∧
      h2aPrefZMod p m p₁ n = prefZMod p m m - prefZMod p m x) ∨
    (∃ y, ((m - p₁ ≤ n ∧ n ≤ m - 2 ∧ y = m + 2 + n) ∨
           (m - 1 ≤ n ∧ n ≤ m - 2 + p₁ ∧ y = n - (m - 2))) ∧
      ((1 ≤ y ∧ y ≤ p₁) ∨ (2 * m + 2 - p₁ ≤ y ∧ y ≤ 2 * m)) ∧
      h2aPrefZMod p m p₁ n =
        prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) + prefZMod p m y) := by
  by_cases c1 : n ≤ m - 1 - p₁
  · left
    refine ⟨m - n, Or.inl ⟨c1, rfl⟩, Or.inl ⟨by omega, by omega⟩, ?_⟩
    unfold h2aPrefZMod
    rw [if_neg (by omega), if_pos c1]
  · by_cases c2 : n ≤ m - 2
    · right
      refine ⟨m + 2 + n, Or.inl ⟨by omega, c2, rfl⟩, Or.inr ⟨by omega, by omega⟩, ?_⟩
      unfold h2aPrefZMod
      rw [if_neg (by omega), if_neg c1, if_pos c2]
    · by_cases c3 : n ≤ m - 2 + p₁
      · right
        refine ⟨n - (m - 2), Or.inr ⟨by omega, c3, rfl⟩, Or.inl ⟨by omega, by omega⟩, ?_⟩
        unfold h2aPrefZMod
        rw [if_neg (by omega), if_neg c1, if_neg c2, if_pos c3]
      · left
        refine ⟨3 * m - 2 - n, Or.inr ⟨by omega, rfl⟩, Or.inr ⟨by omega, by omega⟩, ?_⟩
        unfold h2aPrefZMod
        rw [if_neg (by omega), if_neg c1, if_neg c2, if_neg c3]

lemma h2aPrefZMod_inj {p m p₁ n₁ n₂ : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m - 3)
    (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m - 3)
    (heq : h2aPrefZMod p m p₁ n₁ = h2aPrefZMod p m p₁ n₂) : n₁ = n₂ := by
  rcases h2aPrefZMod_classify (p := p) hm hp1a hp1b h1a h1b with
    ⟨x₁, hx1_def, hx1_rng, hx1_eq⟩ | ⟨y₁, hy1_def, hy1_rng, hy1_eq⟩
  · rcases h2aPrefZMod_classify (p := p) hm hp1a hp1b h2a h2b with
      ⟨x₂, hx2_def, hx2_rng, hx2_eq⟩ | ⟨y₂, hy2_def, hy2_rng, hy2_eq⟩
    · rw [hx1_eq, hx2_eq] at heq
      have hSx : prefZMod p m x₁ = prefZMod p m x₂ := by
        calc
          prefZMod p m x₁ = prefZMod p m m - (prefZMod p m m - prefZMod p m x₁) := by ring
          _ = prefZMod p m m - (prefZMod p m m - prefZMod p m x₂) := by rw [heq]
          _ = prefZMod p m x₂ := by ring
      have hxeq := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hSx
      rcases hx1_def with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hx2_def with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · rw [hx1_eq, hy2_eq] at heq
      have hsum : prefZMod p m x₁ + prefZMod p m y₂ = ((m + p₁ % 2 : ℕ) : ZMod p) := by
        rw [← prefZMod_mirror_sum hp_eq hm hp1a hp1b]
        calc
          prefZMod p m x₁ + prefZMod p m y₂
              = (prefZMod p m (p₁ + 1) + prefZMod p m (2 * m - p₁ + 1)) +
                  ((prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) +
                      prefZMod p m y₂) -
                    (prefZMod p m m - prefZMod p m x₁)) := by ring
          _ = (prefZMod p m (p₁ + 1) + prefZMod p m (2 * m - p₁ + 1)) + 0 := by
                rw [← heq, sub_self]
          _ = prefZMod p m (p₁ + 1) + prefZMod p m (2 * m - p₁ + 1) := add_zero _
      exact False.elim (prefZMod_cross_ne hp_eq hm hp1a hp1b hx1_rng hy2_rng hsum)
  · rcases h2aPrefZMod_classify (p := p) hm hp1a hp1b h2a h2b with
      ⟨x₂, hx2_def, hx2_rng, hx2_eq⟩ | ⟨y₂, hy2_def, hy2_rng, hy2_eq⟩
    · rw [hy1_eq, hx2_eq] at heq
      have hsum : prefZMod p m x₂ + prefZMod p m y₁ = ((m + p₁ % 2 : ℕ) : ZMod p) := by
        rw [← prefZMod_mirror_sum hp_eq hm hp1a hp1b]
        calc
          prefZMod p m x₂ + prefZMod p m y₁
              = (prefZMod p m (p₁ + 1) + prefZMod p m (2 * m - p₁ + 1)) +
                  ((prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1) +
                      prefZMod p m y₁) -
                    (prefZMod p m m - prefZMod p m x₂)) := by ring
          _ = (prefZMod p m (p₁ + 1) + prefZMod p m (2 * m - p₁ + 1)) + 0 := by
                rw [heq, sub_self]
          _ = prefZMod p m (p₁ + 1) + prefZMod p m (2 * m - p₁ + 1) := add_zero _
      exact False.elim (prefZMod_cross_ne hp_eq hm hp1a hp1b hx2_rng hy1_rng hsum)
    · rw [hy1_eq, hy2_eq] at heq
      have hSy : prefZMod p m y₁ = prefZMod p m y₂ := by
        let base := prefZMod p m m - prefZMod p m (p₁ + 1) - prefZMod p m (2 * m - p₁ + 1)
        calc
          prefZMod p m y₁ = (base + prefZMod p m y₁) - base := by ring
          _ = (base + prefZMod p m y₂) - base := by dsimp only [base]; rw [heq]
          _ = prefZMod p m y₂ := by ring
      have hyeq := prefZMod_inj hp_eq (by omega) (by omega) (by omega) (by omega) (by omega) hSy
      rcases hy1_def with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        rcases hy2_def with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega

lemma h2aSeqAux_sum (p m p₁ n k : ℕ) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hmir : elemNat m p₁ + elemNat m (2 * m - p₁) = 2 * m + 1)
    (hbound : k + n ≤ 2 * m - 3) :
    h2aPrefZMod p m p₁ k +
      (waleckiSeqAux (fun j => waleckiZMod p m (h2aIdx m p₁ j)) n k).sum =
      h2aPrefZMod p m p₁ (k + n) := by
  induction n generalizing k with
  | zero =>
    simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    rw [← add_assoc, h2aPrefZMod_step hp_eq hm hp1a hp1b hmir (by omega), ih (k + 1) (by omega)]
    congr 1
    omega

lemma h2aNormalized_valid (p m p₁ : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hp1a : 1 ≤ p₁) (hp1b : p₁ ≤ m - 1)
    (hmir : elemNat m p₁ + elemNat m (2 * m - p₁) = 2 * m + 1)
    (z : ZMod p)
    (hz0 : z ≠ 0) (hzm : z ≠ ((m + 1 : ℕ) : ZMod p))
    (hnzm : -z ≠ ((m + 1 : ℕ) : ZMod p)) (hznz : z ≠ -z)
    (hz_match : (waleckiZMod p m p₁ = z ∧ waleckiZMod p m (2 * m - p₁) = -z) ∨
      (waleckiZMod p m p₁ = -z ∧ waleckiZMod p m (2 * m - p₁) = z))
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ ((m + 1 : ℕ) : ZMod p) ∧ x ≠ z ∧ x ≠ -z) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let _ : NeZero p := ⟨by omega⟩
  let f : ℕ → ZMod p := fun k => waleckiZMod p m (h2aIdx m p₁ k)
  let l₀ := waleckiSeqAux f (2 * m - 3) 0
  have hnodup : l₀.Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    have hidx_eq := waleckiZMod_inj hp_eq (by omega)
      (h2aIdx_lt hm hp1a hp1b (by omega))
      (h2aIdx_lt hm hp1a hp1b (by omega)) hab
    exact h2aIdx_inj hm hp1a hp1b (by omega) (by omega) hidx_eq
  have hlen : l₀.length = 2 * m - 3 := waleckiSeqAux_length f (2 * m - 3) 0
  have hm_ne0 : ((m + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [← waleckiZMod_mid (p := p) (by omega)]
    exact waleckiZMod_ne_zero hp_eq (by omega) (by omega)
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk, rfl⟩ := (waleckiSeqAux_mem f (2 * m - 3) 0 x).mp hx
    simp only [zero_add] at *
    have hlt := h2aIdx_lt hm hp1a hp1b hk
    obtain ⟨havm, hav1, hav3⟩ := h2aIdx_avoids hm hp1a hp1b hk
    rw [hC₀]
    refine ⟨waleckiZMod_ne_zero hp_eq (by omega) hlt, ?_, ?_, ?_⟩
    · intro hmid
      rw [← waleckiZMod_mid (p := p) (m := m) (by omega)] at hmid
      exact havm (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hmid)
    · intro hz
      rcases hz_match with ⟨hm1, _⟩ | ⟨_, hm2⟩
      · rw [← hm1] at hz
        exact hav1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hz)
      · rw [← hm2] at hz
        exact hav3 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hz)
    · intro hnz
      rcases hz_match with ⟨_, hm2⟩ | ⟨hm1, _⟩
      · rw [← hm2] at hnz
        exact hav3 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hnz)
      · rw [← hm1] at hnz
        exact hav1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hnz)
  have hCardC₀ : C₀.card = 2 * m - 3 := by
    rw [card_complement_four p hp z (-z) ((m + 1 : ℕ) : ZMod p)
      hm_ne0 hz0 (neg_ne_zero.mpr hz0) hzm hnzm hznz C₀ hC₀]
    omega
  have hCardL₀ : l₀.toFinset.card = 2 * m - 3 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hCardL₀, ← hCardC₀])
  refine ⟨l₀, hnodup, hEq, ?_⟩
  intro n₁ hn₁ n₂ hn₂ hsum
  rw [hlen] at hn₁ hn₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
  have hs1 : (l₀.take n₁).sum = h2aPrefZMod p m p₁ n₁ := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take f (2 * m - 3) n₁ 0 h1b]
    have h := h2aSeqAux_sum p m p₁ n₁ 0 hp_eq hm hp1a hp1b hmir (by omega)
    have hp0 : h2aPrefZMod p m p₁ 0 = 0 := by unfold h2aPrefZMod; rw [if_pos rfl]
    simpa [hp0] using h
  have hs2 : (l₀.take n₂).sum = h2aPrefZMod p m p₁ n₂ := by
    dsimp only [l₀]
    rw [waleckiSeqAux_take f (2 * m - 3) n₂ 0 h2b]
    have h := h2aSeqAux_sum p m p₁ n₂ 0 hp_eq hm hp1a hp1b hmir (by omega)
    have hp0 : h2aPrefZMod p m p₁ 0 = 0 := by unfold h2aPrefZMod; rw [if_pos rfl]
    simpa [hp0] using h
  rw [hs1, hs2] at hsum
  exact h2aPrefZMod_inj hp_eq hm hp1a hp1b h1a h1b h2a h2b hsum

lemma odd_prime_h2a_mirror (p m : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (z : ZMod p)
    (hz0 : z ≠ 0) (hzm : z ≠ ((m + 1 : ℕ) : ZMod p))
    (hnzm : -z ≠ ((m + 1 : ℕ) : ZMod p)) (hznz : z ≠ -z)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ ((m + 1 : ℕ) : ZMod p) ∧ x ≠ z ∧ x ≠ -z) :
    ∃ l₀ : List (ZMod p), Erdos475.IsValidOrdering C₀ l₀ := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hU := waleckiList_toFinset hp_eq (by omega)
  have hz_mem : z ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]
    exact Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ _⟩
  have hnz_mem : -z ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hz0, Finset.mem_univ _⟩
  obtain ⟨iz, hiz_lt, hiz_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 z).mp hz_mem
  obtain ⟨inz, hinz_lt, hinz_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 (-z)).mp hnz_mem
  simp only [zero_add] at hiz_eq hinz_eq
  have hiz_ne_inz : iz ≠ inz := by
    intro h
    apply hznz
    calc
      z = waleckiZMod p m iz := hiz_eq.symm
      _ = waleckiZMod p m inz := by rw [h]
      _ = -z := hinz_eq
  have hiz_ne_m : iz ≠ m := fun h => hzm (by rw [← hiz_eq, h, waleckiZMod_mid (by omega)])
  have hinz_ne_m : inz ≠ m := fun h => hnzm (by rw [← hinz_eq, h, waleckiZMod_mid (by omega)])
  obtain ⟨h1a, h1b⟩ := elemNat_bounds (by omega) hiz_lt
  obtain ⟨h2a, h2b⟩ := elemNat_bounds (by omega) hinz_lt
  have hnat_sum : elemNat m iz + elemNat m inz = 2 * m + 1 := by
    apply opp_sum_nat_eq_odd hp_eq hm h1a (by omega) h2a (by omega)
    calc
      ((elemNat m iz : ℕ) : ZMod p) + ((elemNat m inz : ℕ) : ZMod p)
          = waleckiZMod p m iz + waleckiZMod p m inz := rfl
      _ = z + (-z) := by rw [hiz_eq, hinz_eq]
      _ = 0 := add_neg_cancel z
  by_cases hlt : iz < inz
  · obtain ⟨hp1a, hp1b, hp3⟩ := elemNat_mirror_of_sum_odd hm hlt hinz_lt hiz_ne_m hinz_ne_m hnat_sum
    subst hp3
    exact h2aNormalized_valid p m iz hp hp_eq hm hp1a hp1b hnat_sum z hz0 hzm hnzm hznz
      (Or.inl ⟨hiz_eq, hinz_eq⟩) C₀ hC₀
  · have hlt' : inz < iz := by omega
    have hnat_sum' : elemNat m inz + elemNat m iz = 2 * m + 1 := by omega
    obtain ⟨hp1a, hp1b, hp3⟩ := elemNat_mirror_of_sum_odd hm hlt' hiz_lt hinz_ne_m hiz_ne_m hnat_sum'
    subst hp3
    exact h2aNormalized_valid p m inz hp hp_eq hm hp1a hp1b hnat_sum' z hz0 hzm hnzm hznz
      (Or.inr ⟨hinz_eq, hiz_eq⟩) C₀ hC₀

lemma two_mul_mid_eq_one {p m : ℕ} (hp_eq : p = 2 * m + 1) :
    (2 : ZMod p) * ((m + 1 : ℕ) : ZMod p) = 1 := by
  have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
  calc
    (2 : ZMod p) * ((m + 1 : ℕ) : ZMod p)
        = ((2 * m + 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
    _ = 0 + 1 := by rw [hp0]
    _ = 1 := zero_add 1

lemma scale_from_mirror (p m : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (w a : ZMod p) (hw0 : w ≠ 0) (ha0 : a ≠ 0)
    (haw : a ≠ w) (hanw : a ≠ -w)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ w ∧ x ≠ a ∧ x ≠ -a) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨by omega⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h2
    let twoN : ℕ := 2
    have hc : ((twoN : ℕ) : ZMod p) = 0 := by dsimp only [twoN]; simpa using h2
    have hv := congrArg ZMod.val hc
    have hlt2 : twoN < p := by dsimp only [twoN]; omega
    have hval : twoN = 0 := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] using hv
    dsimp only [twoN] at hval
    omega
  let d : ZMod p := 2 * w
  have hd0 : d ≠ 0 := mul_ne_zero h2_ne0 hw0
  let z : ZMod p := a / d
  have hz0 : z ≠ 0 := div_ne_zero ha0 hd0
  have hd_mid : d * ((m + 1 : ℕ) : ZMod p) = w := by
    dsimp only [d]
    calc
      (2 * w) * ((m + 1 : ℕ) : ZMod p) = w * ((2 : ZMod p) * ((m + 1 : ℕ) : ZMod p)) := by ring
      _ = w * 1 := by rw [two_mul_mid_eq_one hp_eq]
      _ = w := mul_one w
  have hd_z : d * z = a := mul_div_cancel₀ a hd0
  have hd_nz : d * (-z) = -a := by rw [mul_neg, hd_z]
  have hzm : z ≠ ((m + 1 : ℕ) : ZMod p) := by
    intro h
    apply haw
    rw [← hd_z, ← hd_mid, h]
  have hnzm : -z ≠ ((m + 1 : ℕ) : ZMod p) := by
    intro h
    apply hanw
    have hneg : -a = w := by rw [← hd_nz, ← hd_mid, h]
    calc
      a = -(-a) := (neg_neg a).symm
      _ = -w := by rw [hneg]
  have hznz : z ≠ -z := by
    intro h
    have h2z : (2 : ZMod p) * z = 0 := by
      calc
        (2 : ZMod p) * z = z + z := two_mul z
        _ = z + (-z) := by conv_lhs => rhs; rw [h]
        _ = 0 := add_neg_cancel z
    exact (mul_ne_zero h2_ne0 hz0) h2z
  let C₀ : Finset (ZMod p) := Finset.univ.filter (fun x => d * x ∈ C)
  have hC₀ (x : ZMod p) :
      x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ ((m + 1 : ℕ) : ZMod p) ∧ x ≠ z ∧ x ≠ -z := by
    simp only [C₀, Finset.mem_filter, Finset.mem_univ, true_and, hC]
    have hiff (y : ZMod p) ( target : ZMod p ) (ht : d * y = target) :
        d * x = target ↔ x = y := by
      rw [← ht]
      exact mul_right_inj' hd0
    have h0 : d * x = 0 ↔ x = 0 := mul_eq_zero.trans (or_iff_right hd0)
    rw [Ne, Ne, Ne, Ne, h0, hiff _ w hd_mid, hiff _ a hd_z, hiff _ (-a) hd_nz]
  obtain ⟨l₀, hnodup, hset, hpref⟩ := odd_prime_h2a_mirror p m hp hp_eq hm z hz0 hzm hnzm hznz C₀ hC₀
  have hinj : Function.Injective (fun x : ZMod p => d * x) := fun _ _ h => mul_left_cancel₀ hd0 h
  have hsum_mul (xs : List (ZMod p)) : (xs.map (fun x => d * x)).sum = d * xs.sum := by
    induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih, mul_add]
  refine ⟨l₀.map (fun x => d * x), hnodup.map hinj, ?_, ?_⟩
  · ext y
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hxC₀ : x ∈ C₀ := by rw [← hset, List.mem_toFinset]; exact hx
      simpa [C₀] using hxC₀
    · intro hy
      refine ⟨y / d, ?_, mul_div_cancel₀ y hd0⟩
      rw [← List.mem_toFinset, hset]
      simp [C₀, mul_div_cancel₀ y hd0, hy]
  · intro n₁ hn₁ n₂ hn₂ hs
    rw [List.length_map] at hn₁ hn₂
    rw [← List.map_take, ← List.map_take, hsum_mul, hsum_mul] at hs
    exact hpref n₁ hn₁ n₂ hn₂ (mul_left_cancel₀ hd0 hs)

theorem erdos_475_h2a_antipodal :
    ∀ (p : ℕ), p.Prime → ∀ (u v : ZMod p),
      u ≠ 0 → v ≠ 0 → u ≠ 1 → v ≠ 1 → u ≠ v →
      (u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0) →
      ∀ (C : Finset (ZMod p)),
        (∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  intro p hp u v hu0 hv0 hu1 hv1 huv hanti C hC
  by_cases hp7 : p ≤ 7
  · have h0C : (0 : ZMod p) ∉ C := fun h0 => ((hC 0).mp h0).1 rfl
    have h1_ne0 : (1 : ZMod p) ≠ 0 := by
      let _ : Fact p.Prime := ⟨hp⟩
      exact one_ne_zero
    have hcardC := card_complement_four p hp u v 1 h1_ne0 hu0 hv0 hu1 hv1 huv C hC
    obtain ⟨l, hl⟩ := Erdos475.erdos_475.variants.card_le_three C h0C (by omega)
    exact ⟨l, (Erdos475.validOrdering_iff_isValidOrdering C l).mp hl⟩
  · have hmod : p % 2 = 1 := by
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    let _ : Fact p.Prime := ⟨hp⟩
    have h1_ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
    rcases hanti with hu_anti | hv_anti | huv_anti
    · have hu_neg : u = -1 := eq_neg_of_add_eq_zero_left hu_anti
      have h1_ne_nv : (1 : ZMod p) ≠ -v := by
        intro h
        apply huv
        rw [hu_neg]
        calc
          (-1 : ZMod p) = -(1 : ZMod p) := rfl
          _ = -(-v) := by rw [h]
          _ = v := neg_neg v
      apply scale_from_mirror p (p / 2) hp (by omega) (by omega) v 1 hv0 h1_ne0 hv1.symm h1_ne_nv C
      intro x
      rw [hC, hu_neg]
      tauto
    · have hv_neg : v = -1 := eq_neg_of_add_eq_zero_left hv_anti
      have h1_ne_nu : (1 : ZMod p) ≠ -u := by
        intro h
        apply huv
        rw [hv_neg]
        calc
          u = -(-u) := (neg_neg u).symm
          _ = -1 := by rw [← h]
      apply scale_from_mirror p (p / 2) hp (by omega) (by omega) u 1 hu0 h1_ne0 hu1.symm h1_ne_nu C
      intro x
      rw [hC, hv_neg]
      tauto
    · have hv_neg : v = -u := eq_neg_of_add_eq_zero_right huv_anti
      have hu_ne_n1 : u ≠ -1 := by
        intro h
        apply hv1
        rw [hv_neg, h, neg_neg]
      apply scale_from_mirror p (p / 2) hp (by omega) (by omega) 1 u h1_ne0 hu0 hu1 hu_ne_n1 C
      intro x
      rw [hC, hv_neg]

lemma elemNat_adj_of_sum_two_mul {m i₁ i₂ : ℕ} (hm : 4 ≤ m)
    (hlt : i₁ < i₂) (h₂ : i₂ < 2 * m) (hne1 : i₁ ≠ 1)
    (hsum : elemNat m i₁ + elemNat m i₂ = 2 * m) :
    3 ≤ i₁ ∧ i₁ ≤ 2 * m - 3 ∧ i₂ = i₁ + 1 := by
  unfold elemNat at hsum
  dsimp only [] at hsum
  split_ifs at hsum <;> omega

lemma prefNat_sub_one_ne_of_gap3 {m a b : ℕ} (hm : 4 ≤ m)
    (ha : 3 ≤ a) (hb : b ≤ 2 * m) (hgap : a + 3 ≤ b) :
    prefNat m a - 1 ≠ prefNat m b := by
  intro heq
  unfold prefNat at heq
  dsimp only [] at heq
  split_ifs at heq <;> omega

lemma prefNat_step_zmod_cast {p m i : ℕ} (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m) (hi : i < 2 * m) :
    ((prefNat m i : ℕ) : ZMod p) + waleckiZMod p m i = ((prefNat m (i + 1) : ℕ) : ZMod p) := by
  rcases prefNat_step_nat hm hi with hno | hwrap
  · have hc : ((prefNat m i + elemNat m i : ℕ) : ZMod p) = ((prefNat m (i + 1) : ℕ) : ZMod p) :=
      congrArg (fun k : ℕ => (k : ZMod p)) hno
    simpa [waleckiZMod, Nat.cast_add] using hc
  · have hwrap' : prefNat m i + elemNat m i = p + prefNat m (i + 1) := by omega
    have hc : ((prefNat m i + elemNat m i : ℕ) : ZMod p) = ((p + prefNat m (i + 1) : ℕ) : ZMod p) :=
      congrArg (fun k : ℕ => (k : ZMod p)) hwrap'
    simpa [waleckiZMod, Nat.cast_add] using hc

lemma card_complement_four_one (p : ℕ) (hp : p.Prime) (u v : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) :
    C.card = p - 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hB4 : ({0, 1, u, v} : Finset (ZMod p)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [zero_ne_one, hu0.symm, hv0.symm]),
        Finset.card_insert_of_notMem (by simp [hu1.symm, hv1.symm]),
        Finset.card_insert_of_notMem (by simp [huv]),
        Finset.card_singleton]
  have hEq : C = Finset.univ \ ({0, 1, u, v} : Finset (ZMod p)) := by
    ext x
    simp only [hC, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or]
  rw [hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hB4]

lemma zero_sum_nat_eq_two_mul {p m eu ev : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (heu1 : 2 ≤ eu) (heu2 : eu ≤ 2 * m - 1)
    (hev1 : 2 ≤ ev) (hev2 : ev ≤ 2 * m - 1)
    (hcast : 1 + ((eu : ℕ) : ZMod p) + ((ev : ℕ) : ZMod p) = 0) :
    eu + ev = 2 * m := by
  let _ : NeZero p := ⟨by omega⟩
  let s : ℕ := 1 + eu + ev
  have hc : ((s : ℕ) : ZMod p) = 0 := by
    dsimp only [s]
    simpa [Nat.cast_add, Nat.cast_one] using hcast
  have hv := congrArg ZMod.val hc
  have hmod : s % p = 0 := by
    simpa [ZMod.val_natCast] using hv
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
  dsimp only [s] at hq
  by_cases hq0 : q = 0
  · subst hq0
    omega
  · by_cases hq1 : q = 1
    · subst hq1
      omega
    · have hq2 : 2 ≤ q := by omega
      have hmul : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
      omega

def h2bIdx (i₁ k : ℕ) : ℕ :=
  if k = 0 then 0
  else if k + 1 < i₁ then k + 1
  else k + 3

def h2bPrefNat (m i₁ n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then m
  else if n < i₁ then prefNat m (n + 1) - 1
  else prefNat m (n + 3)

lemma h2bIdx_lt {m i₁ k : ℕ} (hm : 4 ≤ m) (hi1 : 3 ≤ i₁) (hi2 : i₁ ≤ 2 * m - 3)
    (hk : k < 2 * m - 3) : h2bIdx i₁ k < 2 * m := by
  unfold h2bIdx
  split_ifs <;> omega

lemma h2bIdx_inj {i₁ k₁ k₂ : ℕ} (hi1 : 3 ≤ i₁)
    (heq : h2bIdx i₁ k₁ = h2bIdx i₁ k₂) : k₁ = k₂ := by
  unfold h2bIdx at heq
  split_ifs at heq <;> omega

lemma h2bIdx_avoids {i₁ k : ℕ} (hi1 : 3 ≤ i₁) :
    h2bIdx i₁ k ≠ 1 ∧ h2bIdx i₁ k ≠ i₁ ∧ h2bIdx i₁ k ≠ i₁ + 1 := by
  unfold h2bIdx
  split_ifs <;> omega

lemma h2bPrefNat_lt {m i₁ n : ℕ} (hm : 4 ≤ m) (hi1 : 3 ≤ i₁) (hi2 : i₁ ≤ 2 * m - 3)
    (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m - 3) :
    h2bPrefNat m i₁ n < 2 * m + 1 := by
  unfold h2bPrefNat
  by_cases h0 : n = 0
  · omega
  · by_cases h1 : n = 1
    · rw [if_neg h0, if_pos h1]; omega
    · by_cases hlt : n < i₁
      · rw [if_neg h0, if_neg h1, if_pos hlt]
        have hp := prefNat_lt (by omega) (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ 2 * m)
        omega
      · rw [if_neg h0, if_neg h1, if_neg hlt]
        exact prefNat_lt (by omega) (by omega : 1 ≤ n + 3) (by omega : n + 3 ≤ 2 * m)

lemma h2bPrefNat_ne_of_lt {m i₁ n₁ n₂ : ℕ} (hm : 4 ≤ m) (hi1 : 3 ≤ i₁) (hi2 : i₁ ≤ 2 * m - 3)
    (h1a : 1 ≤ n₁) (hlt : n₁ < n₂) (h2b : n₂ ≤ 2 * m - 3) :
    h2bPrefNat m i₁ n₁ ≠ h2bPrefNat m i₁ n₂ := by
  intro heq
  by_cases hn1 : n₁ = 1
  · subst hn1
    have hv1 : h2bPrefNat m i₁ 1 = m := by unfold h2bPrefNat; rw [if_neg (by omega), if_pos rfl]
    by_cases h2lt : n₂ < i₁
    · have hv2 : h2bPrefNat m i₁ n₂ = prefNat m (n₂ + 1) - 1 := by
        unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_pos h2lt]
      rw [hv1, hv2] at heq
      have hpos := prefNat_pos (by omega) (by omega : 1 ≤ n₂ + 1) (by omega : n₂ + 1 < 2 * m)
      have hp2 : prefNat m (n₂ + 1) = prefNat m 2 := by
        rw [prefNat_two (by omega)]; omega
      have hinj := prefNat_inj (by omega) (by omega) (by omega) (by omega) (by omega) hp2
      omega
    · have hv2 : h2bPrefNat m i₁ n₂ = prefNat m (n₂ + 3) := by
        unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_neg h2lt]
      rw [hv1, hv2] at heq
      have hp1 : prefNat m 1 = prefNat m (n₂ + 3) := by
        have hm1 : prefNat m 1 = m := by
          unfold prefNat; dsimp only []; rw [if_neg (by omega), if_pos rfl]
        rw [hm1]; exact heq
      have hinj := prefNat_inj (by omega) (by omega) (by omega) (by omega) (by omega) hp1
      omega
  · by_cases h1lt : n₁ < i₁
    · have hv1 : h2bPrefNat m i₁ n₁ = prefNat m (n₁ + 1) - 1 := by
        unfold h2bPrefNat; rw [if_neg (by omega), if_neg hn1, if_pos h1lt]
      by_cases h2lt : n₂ < i₁
      · have hv2 : h2bPrefNat m i₁ n₂ = prefNat m (n₂ + 1) - 1 := by
          unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_pos h2lt]
        rw [hv1, hv2] at heq
        have hpos1 := prefNat_pos (by omega) (by omega : 1 ≤ n₁ + 1) (by omega : n₁ + 1 < 2 * m)
        have hpos2 := prefNat_pos (by omega) (by omega : 1 ≤ n₂ + 1) (by omega : n₂ + 1 < 2 * m)
        have hinj := prefNat_inj (by omega) (by omega) (by omega) (by omega) (by omega)
          (show prefNat m (n₁ + 1) = prefNat m (n₂ + 1) by omega)
        omega
      · have hv2 : h2bPrefNat m i₁ n₂ = prefNat m (n₂ + 3) := by
          unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_neg h2lt]
        rw [hv1, hv2] at heq
        exact prefNat_sub_one_ne_of_gap3 hm (by omega) (by omega) (by omega) heq
    · have hv1 : h2bPrefNat m i₁ n₁ = prefNat m (n₁ + 3) := by
        unfold h2bPrefNat; rw [if_neg (by omega), if_neg hn1, if_neg h1lt]
      have h2lt : ¬ n₂ < i₁ := by omega
      have hv2 : h2bPrefNat m i₁ n₂ = prefNat m (n₂ + 3) := by
        unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_neg h2lt]
      rw [hv1, hv2] at heq
      have hinj := prefNat_inj (by omega) (by omega) (by omega) (by omega) (by omega) heq
      omega

lemma h2bPrefNat_inj {m i₁ n₁ n₂ : ℕ} (hm : 4 ≤ m) (hi1 : 3 ≤ i₁) (hi2 : i₁ ≤ 2 * m - 3)
    (h1a : 1 ≤ n₁) (h1b : n₁ ≤ 2 * m - 3)
    (h2a : 1 ≤ n₂) (h2b : n₂ ≤ 2 * m - 3)
    (heq : h2bPrefNat m i₁ n₁ = h2bPrefNat m i₁ n₂) : n₁ = n₂ := by
  by_cases hlt1 : n₁ < n₂
  · exact False.elim (h2bPrefNat_ne_of_lt hm hi1 hi2 h1a hlt1 h2b heq)
  · by_cases hlt2 : n₂ < n₁
    · exact False.elim (h2bPrefNat_ne_of_lt hm hi1 hi2 h2a hlt2 h1b heq.symm)
    · omega

lemma h2bPrefNat_step_zmod {p m i₁ k : ℕ} (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hi1 : 3 ≤ i₁) (hi2 : i₁ ≤ 2 * m - 3)
    (hpair : elemNat m i₁ + elemNat m (i₁ + 1) = 2 * m)
    (hk : k < 2 * m - 3) :
    ((h2bPrefNat m i₁ k : ℕ) : ZMod p) + waleckiZMod p m (h2bIdx i₁ k) =
      ((h2bPrefNat m i₁ (k + 1) : ℕ) : ZMod p) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hcur : h2bPrefNat m i₁ 0 = 0 := by unfold h2bPrefNat; rw [if_pos rfl]
    have hidx : h2bIdx i₁ 0 = 0 := by unfold h2bIdx; rw [if_pos rfl]
    have he0 : elemNat m 0 = m := by unfold elemNat; dsimp only []; rw [if_pos rfl]
    have hnxt : h2bPrefNat m i₁ (0 + 1) = m := by
      unfold h2bPrefNat; rw [if_neg (by omega), if_pos (by omega)]
    simp [hcur, hidx, hnxt, waleckiZMod, he0]
  · by_cases hk1 : k = 1
    · subst hk1
      have hcur : h2bPrefNat m i₁ 1 = m := by
        unfold h2bPrefNat; rw [if_neg (by omega), if_pos rfl]
      have hidx : h2bIdx i₁ 1 = 2 := by
        unfold h2bIdx; rw [if_neg (by omega), if_pos (by omega)]
      have hnxt : h2bPrefNat m i₁ (1 + 1) = prefNat m 3 - 1 := by
        unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      rw [hcur, hidx, hnxt]
      have hstep := prefNat_step_zmod_cast hp_eq (by omega) (by omega : 2 < 2 * m)
      rw [prefNat_two (by omega)] at hstep
      have hpos3 := prefNat_pos (by omega) (by omega : 1 ≤ 3) (by omega : 3 < 2 * m)
      have hsplit3 : prefNat m 3 = (prefNat m 3 - 1) + 1 := by omega
      rw [hsplit3] at hstep
      apply add_right_cancel (b := (1 : ZMod p))
      calc
        ((m : ZMod p) + waleckiZMod p m 2) + 1
            = ((m + 1 : ℕ) : ZMod p) + waleckiZMod p m 2 := by push_cast; ring
        _ = (((prefNat m 3 - 1) + 1 : ℕ) : ZMod p) := hstep
        _ = ((prefNat m 3 - 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
    · by_cases hlt : k + 1 < i₁
      · have hcur : h2bPrefNat m i₁ k = prefNat m (k + 1) - 1 := by
          unfold h2bPrefNat; rw [if_neg hk0, if_neg hk1, if_pos (by omega)]
        have hidx : h2bIdx i₁ k = k + 1 := by
          unfold h2bIdx; rw [if_neg hk0, if_pos hlt]
        have hnxt : h2bPrefNat m i₁ (k + 1) = prefNat m (k + 2) - 1 := by
          unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_pos hlt]
        rw [hcur, hidx, hnxt]
        have hstep := prefNat_step_zmod_cast hp_eq (by omega) (by omega : k + 1 < 2 * m)
        have hpos1 := prefNat_pos (by omega) (by omega : 1 ≤ k + 1) (by omega : k + 1 < 2 * m)
        have hpos2 := prefNat_pos (by omega) (by omega : 1 ≤ k + 2) (by omega : k + 2 < 2 * m)
        have hs1 : prefNat m (k + 1) = (prefNat m (k + 1) - 1) + 1 := by omega
        have hs2 : prefNat m (k + 2) = (prefNat m (k + 2) - 1) + 1 := by omega
        rw [hs1, hs2] at hstep
        apply add_right_cancel (b := (1 : ZMod p))
        calc
          (((prefNat m (k + 1) - 1 : ℕ) : ZMod p) + waleckiZMod p m (k + 1)) + 1
              = (((prefNat m (k + 1) - 1) + 1 : ℕ) : ZMod p) + waleckiZMod p m (k + 1) := by
                push_cast; ring
          _ = (((prefNat m (k + 2) - 1) + 1 : ℕ) : ZMod p) := hstep
          _ = ((prefNat m (k + 2) - 1 : ℕ) : ZMod p) + 1 := by push_cast; ring
      · by_cases heq_i : k + 1 = i₁
        · have hcur : h2bPrefNat m i₁ k = prefNat m i₁ - 1 := by
            unfold h2bPrefNat; rw [if_neg hk0, if_neg hk1, if_pos (by omega), heq_i]
          have hidx : h2bIdx i₁ k = i₁ + 2 := by
            unfold h2bIdx; rw [if_neg hk0, if_neg hlt]; omega
          have hnxt : h2bPrefNat m i₁ (k + 1) = prefNat m (i₁ + 3) := by
            unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), heq_i]
          rw [hcur, hidx, hnxt]
          have hs_a := prefNat_step_zmod_cast hp_eq (by omega) (by omega : i₁ < 2 * m)
          have hs_b := prefNat_step_zmod_cast hp_eq (by omega) (by omega : i₁ + 1 < 2 * m)
          have hs_c := prefNat_step_zmod_cast hp_eq (by omega) (by omega : i₁ + 2 < 2 * m)
          have hpos_i := prefNat_pos (by omega) (by omega : 1 ≤ i₁) (by omega : i₁ < 2 * m)
          have hsplit_i : prefNat m i₁ = (prefNat m i₁ - 1) + 1 := by omega
          have hzero_pair : (1 : ZMod p) + waleckiZMod p m i₁ + waleckiZMod p m (i₁ + 1) = 0 := by
            have hp0 : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; simp
            have hnat : 1 + elemNat m i₁ + elemNat m (i₁ + 1) = 2 * m + 1 := by omega
            have hc : ((1 + elemNat m i₁ + elemNat m (i₁ + 1) : ℕ) : ZMod p) = 0 := by
              rw [hnat]; exact hp0
            simpa [waleckiZMod, Nat.cast_add, Nat.cast_one] using hc
          calc
            ((prefNat m i₁ - 1 : ℕ) : ZMod p) + waleckiZMod p m (i₁ + 2)
                = ((prefNat m i₁ - 1 : ℕ) : ZMod p) +
                    ((1 : ZMod p) + waleckiZMod p m i₁ + waleckiZMod p m (i₁ + 1)) +
                    waleckiZMod p m (i₁ + 2) := by rw [hzero_pair, add_zero]
            _ = ((((prefNat m i₁ - 1) + 1 : ℕ) : ZMod p) + waleckiZMod p m i₁) +
                  waleckiZMod p m (i₁ + 1) + waleckiZMod p m (i₁ + 2) := by push_cast; ring
            _ = ((prefNat m i₁ : ℕ) : ZMod p) + waleckiZMod p m i₁ +
                  waleckiZMod p m (i₁ + 1) + waleckiZMod p m (i₁ + 2) := by rw [← hsplit_i]
            _ = ((prefNat m (i₁ + 1) : ℕ) : ZMod p) +
                  waleckiZMod p m (i₁ + 1) + waleckiZMod p m (i₁ + 2) := by rw [hs_a]
            _ = ((prefNat m (i₁ + 2) : ℕ) : ZMod p) + waleckiZMod p m (i₁ + 2) := by rw [hs_b]
            _ = ((prefNat m (i₁ + 3) : ℕ) : ZMod p) := hs_c
        · have hcur : h2bPrefNat m i₁ k = prefNat m (k + 3) := by
            unfold h2bPrefNat; rw [if_neg hk0, if_neg hk1, if_neg (by omega)]
          have hidx : h2bIdx i₁ k = k + 3 := by
            unfold h2bIdx; rw [if_neg hk0, if_neg hlt]
          have hnxt : h2bPrefNat m i₁ (k + 1) = prefNat m (k + 4) := by
            unfold h2bPrefNat; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hcur, hidx, hnxt]
          exact prefNat_step_zmod_cast hp_eq (by omega) (by omega : k + 3 < 2 * m)

lemma h2bSeqAux_sum (p m i₁ n k : ℕ) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hi1 : 3 ≤ i₁) (hi2 : i₁ ≤ 2 * m - 3)
    (hpair : elemNat m i₁ + elemNat m (i₁ + 1) = 2 * m)
    (hbound : k + n ≤ 2 * m - 3) :
    ((h2bPrefNat m i₁ k : ℕ) : ZMod p) +
      (waleckiSeqAux (fun j => waleckiZMod p m (h2bIdx i₁ j)) n k).sum =
      ((h2bPrefNat m i₁ (k + n) : ℕ) : ZMod p) := by
  induction n generalizing k with
  | zero =>
    simp [waleckiSeqAux]
  | succ n ih =>
    simp only [waleckiSeqAux, List.sum_cons]
    rw [← add_assoc, h2bPrefNat_step_zmod hp_eq hm hi1 hi2 hpair (by omega), ih (k + 1) (by omega)]
    congr 2
    omega

lemma h2bBuild_valid (p m i₁ : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (hi1 : 3 ≤ i₁) (hi2 : i₁ ≤ 2 * m - 3)
    (hpair : elemNat m i₁ + elemNat m (i₁ + 1) = 2 * m)
    (u v : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (huv_match : (waleckiZMod p m i₁ = u ∧ waleckiZMod p m (i₁ + 1) = v) ∨
      (waleckiZMod p m i₁ = v ∧ waleckiZMod p m (i₁ + 1) = u))
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : NeZero p := ⟨by omega⟩
  let f : ℕ → ZMod p := fun k => waleckiZMod p m (h2bIdx i₁ k)
  let l := waleckiSeqAux f (2 * m - 3) 0
  have hnodup : l.Nodup := by
    apply waleckiSeqAux_nodup
    intro a b ha hb hab
    have hidx_eq := waleckiZMod_inj hp_eq (by omega)
      (h2bIdx_lt hm hi1 hi2 (by omega))
      (h2bIdx_lt hm hi1 hi2 (by omega)) hab
    exact h2bIdx_inj hi1 hidx_eq
  have hlen : l.length = 2 * m - 3 := waleckiSeqAux_length f (2 * m - 3) 0
  have hSubLC : l.toFinset ⊆ C := by
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨k, hk, rfl⟩ := (waleckiSeqAux_mem f (2 * m - 3) 0 x).mp hx
    simp only [zero_add] at *
    have hlt := h2bIdx_lt hm hi1 hi2 hk
    obtain ⟨hav1, havi1, havi2⟩ := h2bIdx_avoids (k := k) hi1
    rw [hC]
    refine ⟨waleckiZMod_ne_zero hp_eq (by omega) hlt, ?_, ?_, ?_⟩
    · intro h1
      rw [← waleckiZMod_one (p := p) (m := m) (by omega)] at h1
      exact hav1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) h1)
    · intro hu
      rcases huv_match with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact havi1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hu)
      · exact havi2 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hu)
    · intro hv
      rcases huv_match with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact havi2 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hv)
      · exact havi1 (waleckiZMod_inj hp_eq (by omega) hlt (by omega) hv)
  have hCardC : C.card = 2 * m - 3 := by
    rw [card_complement_four_one p hp u v hu0 hv0 hu1 hv1 huv C hC]
    omega
  have hCardL : l.toFinset.card = 2 * m - 3 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEqLC : l.toFinset = C :=
    Finset.eq_of_subset_of_card_le hSubLC (by omega)
  refine ⟨l, hnodup, hEqLC, ?_⟩
  intro n₁ hn₁ n₂ hn₂ hsum
  rw [hlen] at hn₁ hn₂
  obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
  obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
  have hs1 : (l.take n₁).sum = ((h2bPrefNat m i₁ n₁ : ℕ) : ZMod p) := by
    dsimp only [l]
    rw [waleckiSeqAux_take f (2 * m - 3) n₁ 0 h1b]
    have h := h2bSeqAux_sum p m i₁ n₁ 0 hp_eq hm hi1 hi2 hpair (by omega)
    have hp0 : h2bPrefNat m i₁ 0 = 0 := by unfold h2bPrefNat; rw [if_pos rfl]
    simpa [hp0] using h
  have hs2 : (l.take n₂).sum = ((h2bPrefNat m i₁ n₂ : ℕ) : ZMod p) := by
    dsimp only [l]
    rw [waleckiSeqAux_take f (2 * m - 3) n₂ 0 h2b]
    have h := h2bSeqAux_sum p m i₁ n₂ 0 hp_eq hm hi1 hi2 hpair (by omega)
    have hp0 : h2bPrefNat m i₁ 0 = 0 := by unfold h2bPrefNat; rw [if_pos rfl]
    simpa [hp0] using h
  rw [hs1, hs2] at hsum
  have hlt1 : h2bPrefNat m i₁ n₁ < p := by
    have := h2bPrefNat_lt hm hi1 hi2 h1a h1b; omega
  have hlt2 : h2bPrefNat m i₁ n₂ < p := by
    have := h2bPrefNat_lt hm hi1 hi2 h2a h2b; omega
  have hv := congrArg ZMod.val hsum
  have hnat : h2bPrefNat m i₁ n₁ = h2bPrefNat m i₁ n₂ := by
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] using hv
  exact h2bPrefNat_inj hm hi1 hi2 h1a h1b h2a h2b hnat

lemma odd_prime_h2b_zerosum (p m : ℕ) (hp : p.Prime) (hp_eq : p = 2 * m + 1) (hm : 4 ≤ m)
    (u v : ZMod p)
    (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (hno_anti : ¬(u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0))
    (hsum0 : 1 + u + v = 0)
    (C : Finset (ZMod p))
    (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hU := waleckiList_toFinset hp_eq (by omega)
  have hu_mem : u ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]
    exact Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ _⟩
  have hv_mem : v ∈ waleckiList p m := by
    rw [← List.mem_toFinset, hU]
    exact Finset.mem_erase.mpr ⟨hv0, Finset.mem_univ _⟩
  obtain ⟨iu, hiu_lt, hiu_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 u).mp hu_mem
  obtain ⟨iv, hiv_lt, hiv_eq⟩ := (waleckiSeqAux_mem (waleckiZMod p m) (2 * m) 0 v).mp hv_mem
  simp only [zero_add] at hiu_eq hiv_eq
  have hiu_ne_iv : iu ≠ iv := fun h => huv (by rw [← hiu_eq, ← hiv_eq, h])
  have hiu_ne1 : iu ≠ 1 := fun h => hu1 (by rw [← hiu_eq, h, waleckiZMod_one (by omega)])
  have hiv_ne1 : iv ≠ 1 := fun h => hv1 (by rw [← hiv_eq, h, waleckiZMod_one (by omega)])
  have hiu_ne_last : iu ≠ 2 * m - 1 := by
    intro h
    apply hno_anti
    left
    rw [← hiu_eq, h]
    exact waleckiZMod_last_add_one hp_eq (by omega)
  have hiv_ne_last : iv ≠ 2 * m - 1 := by
    intro h
    apply hno_anti
    right; left
    rw [← hiv_eq, h]
    exact waleckiZMod_last_add_one hp_eq (by omega)
  obtain ⟨heu_lo0, heu_hi0⟩ := elemNat_bounds (by omega) hiu_lt
  obtain ⟨hev_lo0, hev_hi0⟩ := elemNat_bounds (by omega) hiv_lt
  have heu_ne1 : elemNat m iu ≠ 1 := by
    intro h
    apply hiu_ne1
    exact elemNat_inj (by omega) hiu_lt (by omega) (h.trans (elemNat_one (by omega)).symm)
  have hev_ne1 : elemNat m iv ≠ 1 := by
    intro h
    apply hiv_ne1
    exact elemNat_inj (by omega) hiv_lt (by omega) (h.trans (elemNat_one (by omega)).symm)
  have heu_ne2m : elemNat m iu ≠ 2 * m := by
    intro h
    apply hiu_ne_last
    exact elemNat_inj (by omega) hiu_lt (by omega) (h.trans (elemNat_last (by omega)).symm)
  have hev_ne2m : elemNat m iv ≠ 2 * m := by
    intro h
    apply hiv_ne_last
    exact elemNat_inj (by omega) hiv_lt (by omega) (h.trans (elemNat_last (by omega)).symm)
  have hnat_sum : elemNat m iu + elemNat m iv = 2 * m := by
    apply zero_sum_nat_eq_two_mul hp_eq hm (by omega) (by omega) (by omega) (by omega)
    have hsum0' := hsum0
    rw [← hiu_eq, ← hiv_eq] at hsum0'
    exact hsum0'
  by_cases hlt : iu < iv
  · obtain ⟨h1, h2, h3⟩ := elemNat_adj_of_sum_two_mul hm hlt hiv_lt hiu_ne1 hnat_sum
    subst h3
    exact h2bBuild_valid p m iu hp hp_eq hm h1 h2 hnat_sum u v hu0 hv0 hu1 hv1 huv
      (Or.inl ⟨hiu_eq, hiv_eq⟩) C hC
  · have hlt' : iv < iu := by omega
    have hnat_sum' : elemNat m iv + elemNat m iu = 2 * m := by omega
    obtain ⟨h1, h2, h3⟩ := elemNat_adj_of_sum_two_mul hm hlt' hiu_lt hiv_ne1 hnat_sum'
    subst h3
    exact h2bBuild_valid p m iv hp hp_eq hm h1 h2 hnat_sum' u v hu0 hv0 hu1 hv1 huv
      (Or.inr ⟨hiv_eq, hiu_eq⟩) C hC

theorem erdos_475_h2b_zerosum :
    ∀ (p : ℕ), p.Prime → ∀ (u v : ZMod p),
      u ≠ 0 → v ≠ 0 → u ≠ 1 → v ≠ 1 → u ≠ v →
      ¬(u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0) →
      1 + u + v = 0 →
      ∀ (C : Finset (ZMod p)),
        (∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l := by
  intro p hp u v hu0 hv0 hu1 hv1 huv hno_anti hsum0 C hC
  by_cases hp7 : p ≤ 7
  · have h0C : (0 : ZMod p) ∉ C := fun h0 => ((hC 0).mp h0).1 rfl
    have hcardC := card_complement_four_one p hp u v hu0 hv0 hu1 hv1 huv C hC
    obtain ⟨l, hl⟩ := Erdos475.erdos_475.variants.card_le_three C h0C (by omega)
    exact ⟨l, (Erdos475.validOrdering_iff_isValidOrdering C l).mp hl⟩
  · have hmod : p % 2 = 1 := by
      by_contra hne
      have h0 : p % 2 = 0 := by omega
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    exact odd_prime_h2b_zerosum p (p / 2) hp (by omega) (by omega) u v
      hu0 hv0 hu1 hv1 huv hno_anti hsum0 C hC

private theorem ordering_of_normalized_complements
    (p : ℕ) [Fact p.Prime]
    (H : ∀ u v : ZMod p,
      u ≠ 0 → v ≠ 0 → u ≠ 1 → v ≠ 1 → u ≠ v →
      ∀ C : Finset (ZMod p),
        (∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l)
    (A : Finset (ZMod p))
    (hcard : A.card + 4 = p)
    (hzero : (0 : ZMod p) ∉ A) :
    ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  let B : Finset (ZMod p) := Finset.univ \ insert 0 A
  have hBcard : B.card = 3 := by
    unfold B
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, ZMod.card, Finset.card_insert_of_notMem hzero]
    omega
  obtain ⟨b, c, d, hbc, hbd, hcd, hB⟩ :=
    Finset.card_eq_three.mp hBcard
  have hmemB (x : ZMod p) :
      x ∈ B ↔ x ≠ 0 ∧ x ∉ A := by
    simp [B]
  have hb : b ≠ 0 :=
    ((hmemB b).mp (by rw [hB]; simp)).1
  have hc : c ≠ 0 :=
    ((hmemB c).mp (by rw [hB]; simp)).1
  have hd : d ≠ 0 :=
    ((hmemB d).mp (by rw [hB]; simp)).1
  have hA (x : ZMod p) :
      x ∈ A ↔ x ≠ 0 ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
    have hx := hmemB x
    rw [hB] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    constructor
    · intro ha
      have hn : ¬ (x = b ∨ x = c ∨ x = d) := by
        intro he
        exact (hx.mp he).2 ha
      refine ⟨?_, fun he => hn (.inl he),
        fun he => hn (.inr (.inl he)),
        fun he => hn (.inr (.inr he))⟩
      intro he
      subst x
      exact hzero ha
    · rintro ⟨hx0, hxb, hxc, hxd⟩
      by_contra ha
      rcases hx.mpr ⟨hx0, ha⟩ with he | he | he
      · exact hxb he
      · exact hxc he
      · exact hxd he
  let C : Finset (ZMod p) :=
    Finset.univ.filter (fun x => b * x ∈ A)
  have hC (x : ZMod p) : x ∈ C ↔ b * x ∈ A := by
    simp [C]
  have he (x y : ZMod p) : b * x = y ↔ x = y / b := by
    rw [eq_div_iff hb, mul_comm b x]
  have hnorm (x : ZMod p) :
      x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ c / b ∧ x ≠ d / b := by
    rw [hC, hA]
    simp only [Ne, he, zero_div, div_self hb]
  have hcb : c / b ≠ 1 := by
    intro h
    have he' := (div_eq_iff hb).mp h
    exact hbc (by simpa using he'.symm)
  have hdb : d / b ≠ 1 := by
    intro h
    have he' := (div_eq_iff hb).mp h
    exact hbd (by simpa using he'.symm)
  have hdiff : c / b ≠ d / b := by
    intro h
    have he' := congrArg (fun z : ZMod p => z * b) h
    simp only [div_mul_cancel₀ _ hb] at he'
    exact hcd he'
  obtain ⟨l, hnodup, hset, hprefix⟩ :=
    H (c / b) (d / b) (div_ne_zero hc hb) (div_ne_zero hd hb)
      hcb hdb hdiff C hnorm
  have hinj : Function.Injective (fun x : ZMod p => b * x) := by
    intro x y h
    exact mul_left_cancel₀ hb h
  have hsum (w : List (ZMod p)) :
      (w.map (fun x => b * x)).sum = b * w.sum := by
    induction w with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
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
  · intro m hm n hn h
    rw [List.length_map] at hm hn
    rw [← List.map_take, ← List.map_take, hsum, hsum] at h
    exact hprefix m hm n hn (mul_left_cancel₀ hb h)

theorem erdos_475_t_eq_p_sub_four_reduction
    (H : ∀ (p : ℕ), p.Prime → ∀ u v : ZMod p,
      u ≠ 0 → v ≠ 0 → u ≠ 1 → v ≠ 1 → u ≠ v →
      ∀ C : Finset (ZMod p),
        (∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering C l) :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 4 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  intro p hp A hcard hzero
  exact @ordering_of_normalized_complements p ⟨hp⟩
    (H p hp) A hcard hzero

theorem erdos_475_t_eq_p_sub_four :
    ∀ (p : ℕ), p.Prime → ∀ (A : Finset (ZMod p)),
      A.card + 4 = p → (0 : ZMod p) ∉ A →
        ∃ l : List (ZMod p), Erdos475.IsValidOrdering A l := by
  apply erdos_475_t_eq_p_sub_four_reduction
  intro p hp u v hu0 hv0 hu1 hv1 huv C hC
  by_cases hanti : u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0
  · exact erdos_475_h2a_antipodal p hp u v hu0 hv0 hu1 hv1 huv hanti C hC
  · by_cases hzero_sum : 1 + u + v = 0
    · exact erdos_475_h2b_zerosum p hp u v hu0 hv0 hu1 hv1 huv hanti hzero_sum C hC
    · exact erdos_475_h2c_general p hp u v hu0 hv0 hu1 hv1 huv hanti hzero_sum C hC

