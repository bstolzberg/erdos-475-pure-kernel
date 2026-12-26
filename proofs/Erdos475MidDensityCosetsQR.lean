import FormalConjectures.ErdosProblems.«475»

open scoped Classical

set_option linter.style.copyright.formalConjectures false
set_option linter.style.namespace false
set_option linter.style.moduleDocstring false

private lemma take_range_of_le : ∀ {m k : ℕ}, k ≤ m → (List.range m).take k = List.range k
  | 0, k, hk => by
    cases Nat.eq_zero_of_le_zero hk
    rfl
  | m + 1, k, hk => by
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ m := by omega
      rw [List.range_succ, List.take_append_of_le_length (by simp [hle])]
      exact take_range_of_le hle
    · simp

private lemma geom_range_sum {R : Type*} [CommRing R] (c h : R) :
    ∀ k : ℕ, (h - 1) * ((List.range k).map (fun i => c * h ^ i)).sum = c * (h ^ k - 1)
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, mul_add, geom_range_sum c h k, pow_succ]
    ring

private lemma pow_eq_pow_inj {p : ℕ} [Fact p.Prime] {h : ZMod p} (hh : h ≠ 0)
    {i j : ℕ} (hij : i ≤ j) (hd : j - i < orderOf h) (heq : h ^ i = h ^ j) : i = j := by
  have h1 : h ^ i * 1 = h ^ i * h ^ (j - i) := by
    rw [mul_one, ← pow_add, Nat.add_sub_cancel' hij, heq]
  have hdvd : orderOf h ∣ (j - i) :=
    orderOf_dvd_iff_pow_eq_one.mpr (mul_left_cancel₀ (pow_ne_zero i hh) h1).symm
  have hz : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hd
  omega

private lemma erdos_475_coset_core (p : ℕ) [Fact p.Prime] (c h : ZMod p)
    (hc : c ≠ 0) (hh : h ≠ 0) (hm : 2 ≤ orderOf h) :
    let l : List (ZMod p) := (List.range (orderOf h)).map (fun i => c * h ^ i)
    Erdos475.IsValidOrdering l.toFinset l ∧
      l.toFinset.card = orderOf h ∧
      (0 : ZMod p) ∉ l.toFinset ∧
      (∀ n ∈ Finset.Icc 1 (orderOf h - 1), (l.take n).sum ≠ 0) ∧
      l.sum = 0 := by
  dsimp only
  set m := orderOf h
  let l : List (ZMod p) := (List.range m).map (fun i => c * h ^ i)
  have hh1 : h - 1 ≠ 0 := by
    intro h0
    have he1 : h = 1 := sub_eq_zero.mp h0
    have hord1 : orderOf h = 1 := by rw [he1, orderOf_one]
    omega
  have hnodup : l.Nodup := by
    refine List.nodup_range.map_on (fun i hi j hj heq => ?_)
    simp only [List.mem_range] at hi hj
    have hpij : h ^ i = h ^ j := mul_left_cancel₀ hc heq
    rcases le_total i j with hij | hji
    · exact pow_eq_pow_inj hh hij (by omega) hpij
    · exact (pow_eq_pow_inj hh hji (by omega) hpij.symm).symm
  have htake_sum : ∀ {k : ℕ}, k ≤ m → (h - 1) * (l.take k).sum = c * (h ^ k - 1) := by
    intro k hk
    have htk : l.take k = (List.range k).map (fun i => c * h ^ i) := by
      dsimp [l]
      rw [← List.map_take, take_range_of_le hk]
    rw [htk]
    exact geom_range_sum c h k
  refine ⟨⟨hnodup, rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk n hn hsum
    simp only [l, List.length_map, List.length_range] at hk hn
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hgeom : c * (h ^ k - 1) = c * (h ^ n - 1) := by
      rw [← htake_sum hk2, ← htake_sum hn2, hsum]
    have hpow : h ^ k = h ^ n := sub_left_inj.mp (mul_left_cancel₀ hc hgeom)
    rcases le_total k n with hkn | hnk
    · exact pow_eq_pow_inj hh hkn (by omega) hpow
    · exact (pow_eq_pow_inj hh hnk (by omega) hpow.symm).symm
  · rw [List.toFinset_card_of_nodup hnodup]
    simp [l]
  · intro h0
    rw [List.mem_toFinset, List.mem_map] at h0
    rcases h0 with ⟨i, _, hi0⟩
    exact mul_ne_zero hc (pow_ne_zero i hh) hi0
  · intro n hn h0
    obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
    have hgeom := htake_sum (by omega : n ≤ m)
    rw [h0, mul_zero] at hgeom
    have hpow : h ^ 0 = h ^ n := by
      rw [pow_zero]
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hgeom.symm).resolve_left hc)).symm
    have hn0 := pow_eq_pow_inj hh (Nat.zero_le n) (by omega) hpow
    omega
  · have hfull : (h - 1) * l.sum = 0 := by
      have hg := geom_range_sum c h m
      have hm1 : h ^ m = 1 := pow_orderOf_eq_one h
      rw [hm1, sub_self, mul_zero] at hg
      exact hg
    exact (mul_eq_zero.mp hfull).resolve_left hh1

theorem erdos_475_multiplicative_cosets_and_qr_mid_density :
    (∀ (p : ℕ) [Fact p.Prime] (c h : ZMod p),
      c ≠ 0 → h ≠ 0 → 2 ≤ orderOf h →
        let l : List (ZMod p) := (List.range (orderOf h)).map (fun i => c * h ^ i)
        Erdos475.IsValidOrdering l.toFinset l ∧
          l.toFinset.card = orderOf h ∧
          (0 : ZMod p) ∉ l.toFinset ∧
          (∀ n ∈ Finset.Icc 1 (orderOf h - 1), (l.take n).sum ≠ 0) ∧
          l.sum = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      let QR : Finset (ZMod p) :=
        (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ IsSquare x)
      let QNR : Finset (ZMod p) :=
        (Finset.univ : Finset (ZMod p)).filter (fun x => ¬ IsSquare x)
      QR.card = (p - 1) / 2 ∧
        QNR.card = (p - 1) / 2 ∧
        (∃ l : List (ZMod p),
          Erdos475.IsValidOrdering QR l ∧
            (∀ n ∈ Finset.Icc 1 (l.length - 1), (l.take n).sum ≠ 0) ∧
            l.sum = 0) ∧
        (∃ l : List (ZMod p),
          Erdos475.IsValidOrdering QNR l ∧
            (∀ n ∈ Finset.Icc 1 (l.length - 1), (l.take n).sum ≠ 0) ∧
            l.sum = 0)) := by
  refine ⟨fun p _ c h hc hh hm => erdos_475_coset_core p c h hc hh hm, ?_⟩
  intro p inst hp5
  dsimp only
  have hp : p.Prime := inst.out
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have h2dvd : 2 ∣ p - 1 := ⟨(p - 1) / 2, by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let u : (ZMod p)ˣ := g ^ 2
  let h : ZMod p := (u : ZMod p)
  have hcard_u : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  have hord_u : orderOf u = (p - 1) / 2 := by
    rw [orderOf_pow' g (Nat.succ_ne_zero 1), hord_g, Nat.gcd_eq_right h2dvd]
  have hord_h : orderOf h = (p - 1) / 2 := by
    have hinj : Function.Injective (Units.coeHom (ZMod p)) := fun _ _ hxy => Units.ext hxy
    have heq : orderOf (Units.coeHom (ZMod p) u) = orderOf u := orderOf_injective _ hinj u
    simpa [h] using heq.trans hord_u
  have hm2 : 2 ≤ orderOf h := by omega
  have hh0 : h ≠ 0 := Units.ne_zero u
  have hg0 : (g : ZMod p) ≠ 0 := Units.ne_zero g
  set QR : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter (fun x => x ≠ 0 ∧ IsSquare x)
  set QNR : Finset (ZMod p) :=
    (Finset.univ : Finset (ZMod p)).filter (fun x => ¬ IsSquare x)
  set m := orderOf h
  let l_qr : List (ZMod p) := (List.range m).map (fun i => (1 : ZMod p) * h ^ i)
  let l_qnr : List (ZMod p) := (List.range m).map (fun i => (g : ZMod p) * h ^ i)
  obtain ⟨hval_qr, hcard_lqr, h0_lqr, hzfree_qr, hsum_qr⟩ :=
    erdos_475_coset_core p (1 : ZMod p) h one_ne_zero hh0 hm2
  obtain ⟨hval_qnr, hcard_lqnr, h0_lqnr, hzfree_qnr, hsum_qnr⟩ :=
    erdos_475_coset_core p (g : ZMod p) h hg0 hh0 hm2
  have hsub_qr : l_qr.toFinset ⊆ QR := by
    intro x hx
    have hx0 : x ≠ 0 := fun h0 => h0_lqr (h0 ▸ hx)
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, ⟨(g : ZMod p) ^ i, ?_⟩⟩
    dsimp [h, u]
    rw [one_mul, ← pow_mul, mul_comm 2 i, pow_mul, sq]
  have hsub_qnr : l_qnr.toFinset ⊆ QNR := by
    intro x hx
    have hx0 : x ≠ 0 := fun h0 => h0_lqnr (h0 ▸ hx)
    rw [List.mem_toFinset, List.mem_map] at hx
    rcases hx with ⟨i, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro ⟨y, hy⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hy
      exact hx0 hy
    have hpow_eq : ((g : ZMod p) * h ^ i) ^ m = (y * y) ^ m :=
      congrArg (fun z : ZMod p => z ^ m) hy
    have hlhs : ((g : ZMod p) * h ^ i) ^ m = (g : ZMod p) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm i m, pow_mul, pow_orderOf_eq_one h, one_pow, mul_one]
    have hrhs : (y * y) ^ m = 1 := by
      have h2m : 2 * m = p - 1 := by omega
      rw [← sq, ← pow_mul, h2m]
      let uy : (ZMod p)ˣ := Units.mk0 y hy0
      have huy1 : uy ^ (p - 1) = 1 := by
        rw [← hcard_u]
        exact pow_card_eq_one
      have hval1 := congrArg Units.val huy1
      simpa [uy, Units.val_pow_eq_pow_val] using hval1
    have hgm_val : (g : ZMod p) ^ m = 1 := by
      rw [← hlhs, hpow_eq, hrhs]
    have hgm : g ^ m = 1 := by
      apply Units.ext
      simpa [Units.val_pow_eq_pow_val] using hgm_val
    have hdvd_gm : orderOf g ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hgm
    rw [hord_g] at hdvd_gm
    have hm0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_gm (by omega)
    omega
  have hdisj : Disjoint QR QNR := by
    refine Finset.disjoint_left.mpr (fun x hx1 hx2 => ?_)
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2.2
  have hsub_erase : QR ∪ QNR ⊆ (Finset.univ : Finset (ZMod p)).erase 0 := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
    rcases Finset.mem_union.mp hx with h1 | h2
    · exact (Finset.mem_filter.mp h1).2.1
    · rintro rfl
      exact (Finset.mem_filter.mp h2).2 ⟨0, by ring⟩
  have hcard_union : QR.card + QNR.card ≤ p - 1 := by
    have hle := Finset.card_le_card hsub_erase
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hle
    exact hle
  have hcard_lqr' : l_qr.toFinset.card = (p - 1) / 2 := hcard_lqr.trans hord_h
  have hcard_lqnr' : l_qnr.toFinset.card = (p - 1) / 2 := hcard_lqnr.trans hord_h
  have hle_qr : (p - 1) / 2 ≤ QR.card := by
    have hle := Finset.card_le_card hsub_qr
    omega
  have hle_qnr : (p - 1) / 2 ≤ QNR.card := by
    have hle := Finset.card_le_card hsub_qnr
    omega
  have hcard_qr : QR.card = (p - 1) / 2 := by omega
  have hcard_qnr : QNR.card = (p - 1) / 2 := by omega
  have heq_qr : l_qr.toFinset = QR :=
    Finset.eq_of_subset_of_card_le hsub_qr (by omega)
  have heq_qnr : l_qnr.toFinset = QNR :=
    Finset.eq_of_subset_of_card_le hsub_qnr (by omega)
  refine ⟨hcard_qr, hcard_qnr, ⟨l_qr, heq_qr ▸ hval_qr, ?_, hsum_qr⟩,
    ⟨l_qnr, heq_qnr ▸ hval_qnr, ?_, hsum_qnr⟩⟩
  · simpa [l_qr, m] using hzfree_qr
  · simpa [l_qnr, m] using hzfree_qnr
