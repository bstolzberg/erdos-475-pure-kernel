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
# All-Primes Alspach Strong / Zero-Free Sequenceability on Antipodal `H2a` (`t = p - 4`)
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

lemma elemNat_last {m : ℕ} (hm : 2 ≤ m) : elemNat m (2 * m - 1) = 2 * m := by
  unfold elemNat
  dsimp only []
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

lemma prefNat_lt {m n : ℕ} (hm : 1 ≤ m) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 * m) :
    prefNat m n < 2 * m + 1 := by
  unfold prefNat
  dsimp only []
  split_ifs <;> omega

lemma prefNat_last_one {m : ℕ} (hm : 2 ≤ m) : prefNat m (2 * m - 1) = 1 := by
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

def waleckiRevAux {α : Type*} (f : ℕ → α) : ℕ → ℕ → List α
  | 0, _ => []
  | k + 1, top => f (top - 1) :: waleckiRevAux f k (top - 1)

lemma waleckiRevAux_length {α : Type*} (f : ℕ → α) (k top : ℕ) :
    (waleckiRevAux f k top).length = k := by
  induction k generalizing top with
  | zero => rfl
  | succ k ih => simp [waleckiRevAux, ih]

lemma waleckiRevAux_take {α : Type*} (f : ℕ → α) (k n top : ℕ) (hn : n ≤ k) :
    (waleckiRevAux f k top).take n = waleckiRevAux f n top := by
  induction k generalizing n top with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | succ k ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [waleckiRevAux, List.take]
      rw [ih n (top - 1) (by omega)]

lemma waleckiRevAux_mem {α : Type*} (f : ℕ → α) (k top : ℕ) (hbound : k ≤ top) (x : α) :
    x ∈ waleckiRevAux f k top ↔ ∃ j, j < k ∧ f (top - 1 - j) = x := by
  induction k generalizing top with
  | zero => simp [waleckiRevAux]
  | succ k ih =>
    simp only [waleckiRevAux, List.mem_cons, ih (top - 1) (by omega)]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨0, by omega, by simp⟩
      · refine ⟨j + 1, by omega, ?_⟩
        congr 1
        omega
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

lemma waleckiRevAux_nodup {α : Type*} (f : ℕ → α) (k top : ℕ) (hbound : k ≤ top)
    (hinj : ∀ a b, a < top → b < top → f a = f b → a = b) :
    (waleckiRevAux f k top).Nodup := by
  induction k generalizing top with
  | zero => simp [waleckiRevAux]
  | succ k ih =>
    simp only [waleckiRevAux, List.nodup_cons, waleckiRevAux_mem f k (top - 1) (by omega)]
    refine ⟨?_, ih (top - 1) (by omega) (fun a b ha hb hab => hinj a b (by omega) (by omega) hab)⟩
    rintro ⟨j, hj, heq⟩
    have hidx := hinj (top - 1 - 1 - j) (top - 1) (by omega) (by omega) heq
    omega

lemma waleckiRevAux_sum (p m n top : ℕ) (hp_eq : p = 2 * m + 1) (hm : 1 ≤ m)
    (h1 : n ≤ top) (h2 : top ≤ 2 * m) :
    ((prefNat m (top - n) : ℕ) : ZMod p) + (waleckiRevAux (waleckiZMod p m) n top).sum =
      ((prefNat m top : ℕ) : ZMod p) := by
  induction n generalizing top with
  | zero =>
    have hsub : top - 0 = top := by omega
    simp [waleckiRevAux, hsub]
  | succ n ih =>
    simp only [waleckiRevAux, List.sum_cons]
    have hih := ih (top - 1) (by omega) (by omega)
    have hidx : top - 1 - n = top - (n + 1) := by omega
    rw [hidx] at hih
    have hstep := prefNat_step_zmod hp_eq hm (i := top - 1) (by omega)
    have htop : top - 1 + 1 = top := by omega
    rw [htop] at hstep
    calc ((prefNat m (top - (n + 1)) : ℕ) : ZMod p) +
          (waleckiZMod p m (top - 1) + (waleckiRevAux (waleckiZMod p m) n (top - 1)).sum)
        = (((prefNat m (top - (n + 1)) : ℕ) : ZMod p) +
            (waleckiRevAux (waleckiZMod p m) n (top - 1)).sum) + waleckiZMod p m (top - 1) := by ring
      _ = ((prefNat m (top - 1) : ℕ) : ZMod p) + waleckiZMod p m (top - 1) := by rw [hih]
      _ = ((prefNat m top : ℕ) : ZMod p) := hstep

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

def h2aZFList0 (p m : ℕ) : List (ZMod p) :=
  waleckiRevAux (waleckiZMod p m) (2 * m - 3) (2 * m - 1)

lemma odd_prime_zerofree_h2a_qw0 (p m : ℕ) (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ waleckiZMod p m 0) :
    ∃ l₀ : List (ZMod p),
      Erdos475.IsValidOrdering C₀ l₀ ∧
        ∀ r ∈ Finset.Icc 1 l₀.length, (l₀.take r).sum ≠ 0 := by
  let _ : NeZero p := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  let l₀ := h2aZFList0 p m
  have hnodup : l₀.Nodup :=
    waleckiRevAux_nodup _ (2 * m - 3) (2 * m - 1) (by omega)
      (fun a b ha hb hab => waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hab)
  have hlen : l₀.length = 2 * m - 3 := waleckiRevAux_length _ _ _
  have hw1 : waleckiZMod p m 1 = 1 := by simp [waleckiZMod, elemNat_one hm]
  have hwLast : waleckiZMod p m (2 * m - 1) = -1 := by
    have hl : elemNat m (2 * m - 1) = 2 * m := elemNat_last hm
    have hpcast : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    have hpeq : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by simpa [hp_eq] using hpcast
    have h2m_neg : ((2 * m : ℕ) : ZMod p) = -1 :=
      eq_neg_of_add_eq_zero_left (by simpa [Nat.cast_add] using hpeq)
    simp [waleckiZMod, hl, h2m_neg]
  have h1ne0 : (1 : ZMod p) ≠ 0 := by rw [← hw1]; exact waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hm1ne0 : (-1 : ZMod p) ≠ 0 := by rw [← hwLast]; exact waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hm1ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h; rw [← hwLast, ← hw1] at h
    have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hw0ne0 : waleckiZMod p m 0 ≠ 0 := waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hw0ne1 : waleckiZMod p m 0 ≠ 1 := by
    intro h; rw [← hw1] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hw0nem1 : waleckiZMod p m 0 ≠ -1 := by
    intro h; rw [← hwLast] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hCEq : C₀ = ((((Finset.univ : Finset (ZMod p)).erase 0).erase 1).erase (-1)).erase
      (waleckiZMod p m 0) := by
    ext x
    simp only [hC₀, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hCardC : C₀.card = 2 * m - 3 := by
    rw [hCEq,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw0nem1, Finset.mem_erase.mpr ⟨hw0ne1, Finset.mem_erase.mpr ⟨hw0ne0, Finset.mem_univ _⟩⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm1ne1, Finset.mem_erase.mpr ⟨hm1ne0, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    omega
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [hC₀]
    dsimp only [l₀, h2aZFList0] at hx
    rw [waleckiRevAux_mem _ (2 * m - 3) (2 * m - 1) (by omega)] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_, ?_, ?_⟩
    · intro h; rw [← hw1] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
    · intro h; rw [← hwLast] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
    · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hCardL : l₀.toFinset.card = 2 * m - 3 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ := Finset.eq_of_subset_of_card_le hSub (by omega)
  have hsum_formula (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m - 3) :
      (l₀.take r).sum =
        ((prefNat m (2 * m - 1) : ℕ) : ZMod p) - ((prefNat m (2 * m - 1 - r) : ℕ) : ZMod p) := by
    dsimp only [l₀, h2aZFList0]
    rw [waleckiRevAux_take _ (2 * m - 3) r (2 * m - 1) hr2]
    exact eq_sub_of_add_eq' (waleckiRevAux_sum p m r (2 * m - 1) hp_eq hm1 (by omega) (by omega))
  refine ⟨l₀, ⟨hnodup, hEq, ?_⟩, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hsum
    rw [hlen] at hr₁ hr₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hr₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hr₂
    rw [hsum_formula r₁ h1a h1b, hsum_formula r₂ h2a h2b] at hsum
    have hcast : ((prefNat m (2 * m - 1 - r₁) : ℕ) : ZMod p) =
        ((prefNat m (2 * m - 1 - r₂) : ℕ) : ZMod p) := by
      have hneg : -((prefNat m (2 * m - 1 - r₁) : ℕ) : ZMod p) =
          -((prefNat m (2 * m - 1 - r₂) : ℕ) : ZMod p) :=
        add_left_cancel (by simpa only [sub_eq_add_neg] using hsum)
      exact neg_inj.mp hneg
    have hidx := prefNat_cast_inj hp_eq hm1 (by omega) (by omega) (by omega) (by omega) hcast
    omega
  · intro r hr
    rw [hlen] at hr
    obtain ⟨hra, hrb⟩ := Finset.mem_Icc.mp hr
    rw [hsum_formula r hra hrb]
    intro h0
    have hcast := (sub_eq_zero.mp h0).symm
    have hidx := prefNat_cast_inj hp_eq hm1 (by omega) (by omega) (by omega) (by omega) hcast
    omega

def h2aZFListMid (p m qw : ℕ) : List (ZMod p) :=
  waleckiRevAux (waleckiZMod p m) (qw - 2) qw ++
    (waleckiZMod p m 0 :: waleckiRevAux (waleckiZMod p m) (2 * m - 2 - qw) (2 * m - 1))

def idxH2aZF (m qw r : ℕ) : ℕ :=
  if r ≤ qw - 2 then qw - r
  else if r = qw - 1 then 2 * m - 1
  else 2 * m - 1 - (r - (qw - 1))

lemma h2aZFListMid_take_sum (p m qw r : ℕ) (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (hq1 : 2 ≤ qw) (hq2 : qw ≤ 2 * m - 2)
    (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * m - 3) :
    ((h2aZFListMid p m qw).take r).sum =
      ((prefNat m qw : ℕ) : ZMod p) - ((prefNat m (idxH2aZF m qw r) : ℕ) : ZMod p) := by
  have hm1 : 1 ≤ m := by omega
  unfold h2aZFListMid idxH2aZF
  have hlen1 : (waleckiRevAux (waleckiZMod p m) (qw - 2) qw).length = qw - 2 :=
    waleckiRevAux_length _ _ _
  by_cases hle : r ≤ qw - 2
  · rw [if_pos hle]
    rw [List.take_append_of_le_length (by omega), waleckiRevAux_take _ (qw - 2) r qw hle]
    exact eq_sub_of_add_eq' (waleckiRevAux_sum p m r qw hp_eq hm1 (by omega) (by omega))
  · rw [if_neg hle]
    rw [list_take_append_ge _ _ r (by omega), hlen1]
    have hs1 := eq_sub_of_add_eq' (waleckiRevAux_sum p m (qw - 2) qw hp_eq hm1 (by omega) (by omega))
    have hqsub : qw - (qw - 2) = 2 := by omega
    rw [hqsub] at hs1
    have hstep0 := prefNat_step_zmod hp_eq hm1 (i := 0) (by omega)
    have hstep1 := prefNat_step_zmod hp_eq hm1 (i := 1) (by omega)
    have hp0 : prefNat m 0 = 0 := by unfold prefNat; dsimp only []; rfl
    have hw1 : waleckiZMod p m 1 = 1 := by simp [waleckiZMod, elemNat_one hm]
    have hplast : ((prefNat m (2 * m - 1) : ℕ) : ZMod p) = 1 := by
      simp [prefNat_last_one hm]
    rw [hp0, Nat.cast_zero, zero_add] at hstep0
    rw [hw1] at hstep1
    by_cases heq : r = qw - 1
    · rw [if_pos heq]
      have hdiff1 : r - (qw - 2) = 1 := by omega
      rw [hdiff1]
      simp only [List.take, List.sum_append, List.sum_cons, List.sum_nil, add_zero]
      rw [hs1, hstep0, ← hstep1, hplast]
      ring
    · rw [if_neg heq]
      obtain ⟨t, ht⟩ : ∃ t, r - (qw - 2) = t + 1 := ⟨r - (qw - 1), by omega⟩
      have ht_eq : t = r - (qw - 1) := by omega
      rw [ht]
      simp only [List.take, List.sum_append, List.sum_cons]
      rw [waleckiRevAux_take _ (2 * m - 2 - qw) t (2 * m - 1) (by omega)]
      have hs3 := eq_sub_of_add_eq'
        (waleckiRevAux_sum p m t (2 * m - 1) hp_eq hm1 (by omega) (by omega))
      rw [hs1, hs3, hstep0, ← hstep1, hplast, ht_eq]
      ring

lemma odd_prime_zerofree_h2a_qw_mid (p m qw : ℕ) (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (hq1 : 2 ≤ qw) (hq2 : qw ≤ 2 * m - 2)
    (C₀ : Finset (ZMod p))
    (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ waleckiZMod p m qw) :
    ∃ l₀ : List (ZMod p),
      Erdos475.IsValidOrdering C₀ l₀ ∧
        ∀ r ∈ Finset.Icc 1 l₀.length, (l₀.take r).sum ≠ 0 := by
  let _ : NeZero p := ⟨by omega⟩
  have hm1 : 1 ≤ m := by omega
  let l₀ := h2aZFListMid p m qw
  have hnodup1 : (waleckiRevAux (waleckiZMod p m) (qw - 2) qw).Nodup :=
    waleckiRevAux_nodup _ (qw - 2) qw (by omega)
      (fun a b ha hb hab => waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hab)
  have hnodup3 : (waleckiRevAux (waleckiZMod p m) (2 * m - 2 - qw) (2 * m - 1)).Nodup :=
    waleckiRevAux_nodup _ (2 * m - 2 - qw) (2 * m - 1) (by omega)
      (fun a b ha hb hab => waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hab)
  have hnodup23 : (waleckiZMod p m 0 :: waleckiRevAux (waleckiZMod p m) (2 * m - 2 - qw) (2 * m - 1)).Nodup := by
    rw [List.nodup_cons, waleckiRevAux_mem _ (2 * m - 2 - qw) (2 * m - 1) (by omega)]
    refine ⟨?_, hnodup3⟩
    rintro ⟨j, hj, heq⟩
    have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) heq
    omega
  have hnodup : l₀.Nodup := by
    dsimp only [l₀, h2aZFListMid]
    rw [List.nodup_append]
    refine ⟨hnodup1, hnodup23, ?_⟩
    intro x hx y hy hxy
    rw [waleckiRevAux_mem _ (qw - 2) qw (by omega)] at hx
    obtain ⟨j₁, hj₁, rfl⟩ := hx
    rw [List.mem_cons, waleckiRevAux_mem _ (2 * m - 2 - qw) (2 * m - 1) (by omega)] at hy
    rcases hy with rfl | ⟨j₃, hj₃, rfl⟩
    · have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hxy; omega
    · have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) hxy; omega
  have hlen : l₀.length = 2 * m - 3 := by
    dsimp only [l₀, h2aZFListMid]
    rw [List.length_append, List.length_cons, waleckiRevAux_length, waleckiRevAux_length]
    omega
  have hw1 : waleckiZMod p m 1 = 1 := by simp [waleckiZMod, elemNat_one hm]
  have hwLast : waleckiZMod p m (2 * m - 1) = -1 := by
    have hl : elemNat m (2 * m - 1) = 2 * m := elemNat_last hm
    have hpcast : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    have hpeq : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by simpa [hp_eq] using hpcast
    have h2m_neg : ((2 * m : ℕ) : ZMod p) = -1 :=
      eq_neg_of_add_eq_zero_left (by simpa [Nat.cast_add] using hpeq)
    simp [waleckiZMod, hl, h2m_neg]
  have h1ne0 : (1 : ZMod p) ≠ 0 := by rw [← hw1]; exact waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hm1ne0 : (-1 : ZMod p) ≠ 0 := by rw [← hwLast]; exact waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hm1ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h; rw [← hwLast, ← hw1] at h
    have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hwqne0 : waleckiZMod p m qw ≠ 0 := waleckiZMod_ne_zero hp_eq hm1 (by omega)
  have hwqne1 : waleckiZMod p m qw ≠ 1 := by
    intro h; rw [← hw1] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hwqnem1 : waleckiZMod p m qw ≠ -1 := by
    intro h; rw [← hwLast] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hCEq : C₀ = ((((Finset.univ : Finset (ZMod p)).erase 0).erase 1).erase (-1)).erase
      (waleckiZMod p m qw) := by
    ext x
    simp only [hC₀, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  have hCardC : C₀.card = 2 * m - 3 := by
    rw [hCEq,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwqnem1, Finset.mem_erase.mpr ⟨hwqne1, Finset.mem_erase.mpr ⟨hwqne0, Finset.mem_univ _⟩⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hm1ne1, Finset.mem_erase.mpr ⟨hm1ne0, Finset.mem_univ _⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h1ne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, ZMod.card]
    omega
  have hSub : l₀.toFinset ⊆ C₀ := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [hC₀]
    dsimp only [l₀, h2aZFListMid] at hx
    rw [List.mem_append, List.mem_cons,
      waleckiRevAux_mem _ (qw - 2) qw (by omega),
      waleckiRevAux_mem _ (2 * m - 2 - qw) (2 * m - 1) (by omega)] at hx
    rcases hx with ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_, ?_, ?_⟩
      · intro h; rw [← hw1] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; rw [← hwLast] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_, ?_, ?_⟩
      · intro h; rw [← hw1] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; rw [← hwLast] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
    · refine ⟨waleckiZMod_ne_zero hp_eq hm1 (by omega), ?_, ?_, ?_⟩
      · intro h; rw [← hw1] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; rw [← hwLast] at h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
      · intro h; have := waleckiZMod_inj hp_eq hm1 (by omega) (by omega) h; omega
  have hCardL : l₀.toFinset.card = 2 * m - 3 := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hEq : l₀.toFinset = C₀ := Finset.eq_of_subset_of_card_le hSub (by omega)
  refine ⟨l₀, ⟨hnodup, hEq, ?_⟩, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hsum
    rw [hlen] at hr₁ hr₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hr₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hr₂
    rw [h2aZFListMid_take_sum p m qw r₁ hp_eq hm hq1 hq2 h1a h1b,
        h2aZFListMid_take_sum p m qw r₂ hp_eq hm hq1 hq2 h2a h2b] at hsum
    have hcast : ((prefNat m (idxH2aZF m qw r₁) : ℕ) : ZMod p) =
        ((prefNat m (idxH2aZF m qw r₂) : ℕ) : ZMod p) := by
      have hneg : -((prefNat m (idxH2aZF m qw r₁) : ℕ) : ZMod p) =
          -((prefNat m (idxH2aZF m qw r₂) : ℕ) : ZMod p) :=
        add_left_cancel (by simpa only [sub_eq_add_neg] using hsum)
      exact neg_inj.mp hneg
    have hi1a : 1 ≤ idxH2aZF m qw r₁ := by unfold idxH2aZF; split_ifs <;> omega
    have hi1b : idxH2aZF m qw r₁ ≤ 2 * m := by unfold idxH2aZF; split_ifs <;> omega
    have hi2a : 1 ≤ idxH2aZF m qw r₂ := by unfold idxH2aZF; split_ifs <;> omega
    have hi2b : idxH2aZF m qw r₂ ≤ 2 * m := by unfold idxH2aZF; split_ifs <;> omega
    have hidx := prefNat_cast_inj hp_eq hm1 hi1a hi1b hi2a hi2b hcast
    unfold idxH2aZF at hidx
    split_ifs at hidx <;> omega
  · intro r hr
    rw [hlen] at hr
    obtain ⟨hra, hrb⟩ := Finset.mem_Icc.mp hr
    rw [h2aZFListMid_take_sum p m qw r hp_eq hm hq1 hq2 hra hrb]
    intro h0
    have hcast := (sub_eq_zero.mp h0).symm
    have hia : 1 ≤ idxH2aZF m qw r := by unfold idxH2aZF; split_ifs <;> omega
    have hib : idxH2aZF m qw r ≤ 2 * m := by unfold idxH2aZF; split_ifs <;> omega
    have hidx := prefNat_cast_inj hp_eq hm1 hia hib (by omega) (by omega) hcast
    unfold idxH2aZF at hidx
    split_ifs at hidx <;> omega

lemma odd_prime_zerofree_h2a_canon (p m : ℕ) (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (w : ZMod p) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hwm1 : w ≠ -1)
    (C₀ : Finset (ZMod p)) (hC₀ : ∀ x, x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ w) :
    ∃ l₀ : List (ZMod p),
      Erdos475.IsValidOrdering C₀ l₀ ∧
        ∀ r ∈ Finset.Icc 1 l₀.length, (l₀.take r).sum ≠ 0 := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨qw, hqw_lt, hw_eq⟩ := waleckiZMod_surj hp_eq hm1 w hw0
  have hqw_ne1 : qw ≠ 1 := by
    intro h; subst h
    exact hw1 (by simpa [waleckiZMod, elemNat_one hm] using hw_eq.symm)
  have hqw_nelast : qw ≠ 2 * m - 1 := by
    intro h; subst h
    have hl : elemNat m (2 * m - 1) = 2 * m := elemNat_last hm
    have hpcast : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    have hpeq : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by simpa [hp_eq] using hpcast
    have h2m_neg : ((2 * m : ℕ) : ZMod p) = -1 :=
      eq_neg_of_add_eq_zero_left (by simpa [Nat.cast_add] using hpeq)
    exact hwm1 (by simpa [waleckiZMod, hl, h2m_neg] using hw_eq.symm)
  have hC₀' (x : ZMod p) : x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ waleckiZMod p m qw := by
    simpa [hw_eq] using hC₀ x
  by_cases hq0 : qw = 0
  · subst hq0
    exact odd_prime_zerofree_h2a_qw0 p m hp_eq hm C₀ hC₀'
  · exact odd_prime_zerofree_h2a_qw_mid p m qw hp_eq hm (by omega) (by omega) C₀ hC₀'

lemma odd_prime_zerofree_h2a (p m : ℕ) [Fact p.Prime] (hp_eq : p = 2 * m + 1) (hm : 2 ≤ m)
    (u v : ZMod p) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (hanti : u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0)
    (C : Finset (ZMod p)) (hC : ∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) :
    ∃ l : List (ZMod p),
      Erdos475.IsValidOrdering C l ∧
        ∀ r ∈ Finset.Icc 1 l.length, (l.take r).sum ≠ 0 := by
  rcases hanti with hu_neg | hv_neg | huv_neg
  · have hu_eq : u = -1 := eq_neg_of_add_eq_zero_left hu_neg
    have hvm1 : v ≠ -1 := by rw [← hu_eq]; exact huv.symm
    have hC' (x : ZMod p) : x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ v := by
      simpa [hu_eq] using hC x
    exact odd_prime_zerofree_h2a_canon p m hp_eq hm v hv0 hv1 hvm1 C hC'
  · have hv_eq : v = -1 := eq_neg_of_add_eq_zero_left hv_neg
    have hum1 : u ≠ -1 := by rw [← hv_eq]; exact huv
    have hC' (x : ZMod p) : x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ u := by
      rw [hC, hv_eq]
      tauto
    exact odd_prime_zerofree_h2a_canon p m hp_eq hm u hu0 hu1 hum1 C hC'
  · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv_neg
    let C₀ : Finset (ZMod p) := Finset.univ.filter (fun x => u * x ∈ C)
    have hmem (x : ZMod p) : x ∈ C₀ ↔ u * x ∈ C := by simp [C₀]
    have he (x y : ZMod p) : u * x = y ↔ x = y / u := by rw [eq_div_iff hu0, mul_comm u x]
    let w : ZMod p := 1 / u
    have hw0 : w ≠ 0 := div_ne_zero one_ne_zero hu0
    have hw1 : w ≠ 1 := by
      intro h
      have he' := (div_eq_iff hu0).mp h
      exact hu1 (by simpa using he'.symm)
    have hwm1 : w ≠ -1 := by
      intro h
      have he' := (div_eq_iff hu0).mp h
      have h1 : (1 : ZMod p) = -u := by simpa using he'
      exact hv1 (hv_eq.trans h1.symm)
    have hC₀ (x : ZMod p) : x ∈ C₀ ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ x ≠ w := by
      rw [hmem, hC, hv_eq]
      have hneg_div : (-u : ZMod p) / u = -1 := by rw [neg_div, div_self hu0]
      simp only [w, Ne, he, zero_div, div_self hu0, hneg_div]
      tauto
    obtain ⟨l₀, hvalid₀, hzf₀⟩ := odd_prime_zerofree_h2a_canon p m hp_eq hm w hw0 hw1 hwm1 C₀ hC₀
    exact ⟨l₀.map (fun x => u * x), scale_zerofree_valid_ordering u hu0 hmem hvalid₀ hzf₀⟩

theorem erdos_475_zerofree_h2a_antipodal :
    ∀ (p : ℕ), p.Prime → ∀ (u v : ZMod p),
      u ≠ 0 → v ≠ 0 → u ≠ 1 → v ≠ 1 → u ≠ v →
      (u + 1 = 0 ∨ v + 1 = 0 ∨ u + v = 0) →
      ∀ (C : Finset (ZMod p)),
        (∀ x, x ∈ C ↔ x ≠ 0 ∧ x ≠ 1 ∧ x ≠ u ∧ x ≠ v) →
        ∃ l : List (ZMod p),
          Erdos475.IsValidOrdering C l ∧
            ∀ m ∈ Finset.Icc 1 l.length, (l.take m).sum ≠ 0 := by
  intro p hp u v hu0 hv0 hu1 hv1 huv hanti C hC
  have hp2 : 2 ≤ p := hp.two_le
  let _ : NeZero p := ⟨by omega⟩
  have hu_lt : u.val < p := ZMod.val_lt u
  have hv_lt : v.val < p := ZMod.val_lt v
  have huv_val : u.val ≠ v.val := by
    intro h
    apply huv
    rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v, h]
  have hu0_val : u.val ≠ 0 := by
    intro h; apply hu0; rw [← ZMod.natCast_zmod_val u, h]; simp
  have hv0_val : v.val ≠ 0 := by
    intro h; apply hv0; rw [← ZMod.natCast_zmod_val v, h]; simp
  have hu1_val : u.val ≠ 1 := by
    intro h; apply hu1; rw [← ZMod.natCast_zmod_val u, h]; simp
  have hv1_val : v.val ≠ 1 := by
    intro h; apply hv1; rw [← ZMod.natCast_zmod_val v, h]; simp
  have hp4 : 4 ≤ p := by omega
  have hmod : p % 2 = 1 := by
    by_contra hne
    have h0 : p % 2 = 0 := by omega
    have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
  exact @odd_prime_zerofree_h2a p (p / 2) ⟨hp⟩ (by omega) (by omega) u v hu0 hv0 hu1 hv1 huv hanti C hC
