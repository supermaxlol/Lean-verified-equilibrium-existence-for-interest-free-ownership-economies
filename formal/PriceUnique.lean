import FisherUnique

/-! Stage 674: unique holdings and unique prices in the Fisher markets of stages 661/662 for
strictly quasi-concave certainty equivalents (662's open item: price uniqueness beyond the linear case).

Setting as in 662: `Eqm B M x q` is any competitive equilibrium, each `M k` is concave and homogeneous of
degree one on the nonnegative orthant `C`, and budgets `B k > 0`. Stage 662 proved that all equilibria give
every household the same value `M k (x k)`; it left holdings and (outside the linear case) prices open.

(i)   `holdings_unique`: if `M k` is STRICTLY quasi-concave between distinct holdings of equal positive value
      (`StrictQC`), all equilibria have the same holdings. Proof: values agree (662), so a different holding
      for one household makes the midpoint allocation strictly better for it and weakly better for all, and
      the midpoint is feasible; that beats the Eisenberg–Gale maximum every equilibrium attains (662).
(ii)  `deriv_eq_of_le`: if `φ` has derivative `D` at `0` and `φ t − φ 0 ≤ t c` near `0`, then `D = c`.
(iii) `price_formula`: if `M k` has partial derivative `D k z j` at holdings with `z j > 0`, then at every
      equilibrium, for any household holding issue `j`, `q j = B k · D k (x k) j / M k (x k)`. Proof: 662's
      `ratio_le` along `x k ± t eⱼ` (budgets bind) and (ii).
(iv)  `prices_unique`: every issue is held by someone (supplies clear), so with (i) and (iii) all equilibria
      have the same prices.

For CRRA certainty equivalents `M(z) = (Σ π_s (R z)_s^(1−δ))^(1/(1−δ))` with `δ > 0`, all `π_s > 0` and payoff
matrix `R` with independent columns (516's `hinj`), `M` is concave, homogeneous, differentiable where `R z > 0`,
and strictly quasi-concave: equal values at distinct `z ≠ w` force `R z, R w` non-proportional (homogeneity),
and the CES aggregator is strictly concave off rays (on paper, not formalised here). So CRRA Fisher markets
with independent payoffs have unique holdings and unique prices. Linear `M` (risk neutral) is excluded:
holdings need not be unique there (662), though prices are (662 `prices_unique`).
Status: PARTIAL. Integrated and compiled in the library. -/
noncomputable section
open Set Finset Filter Topology

namespace PriceUnique
open MixedFisher FisherUnique

variable {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] [Nonempty ι]
variable {B : ι → ℝ} {M : ι → (J → ℝ) → ℝ}

/-- Strict quasi-concavity between distinct holdings of equal positive value. -/
def StrictQC (M : ι → (J → ℝ) → ℝ) : Prop :=
  ∀ k (z w : J → ℝ), z ∈ C → w ∈ C → 0 < M k z → M k z = M k w → z ≠ w →
    M k z < M k ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • w)

omit [DecidableEq J] [Nonempty ι] in
/-- (i) Holdings are unique. -/
theorem holdings_unique (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hsq : StrictQC M) (hB : ∀ k, 0 < B k)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : x = x' := by
  by_contra hne
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ x' k := by
    by_contra h
    exact hne (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have hu := he.2.2.2.2.1
  have hv : ∀ i, M i (x i) = M i (x' i) := values_unique hhom hconc hB he he'
  set m : ι → J → ℝ := fun i => (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • x' i
  have hmC : ∀ i, m i ∈ (C : Set (J → ℝ)) := fun i j => by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [he.1.1 i j, he'.1.1 i j]
  have hm : Feas m := ⟨hmC, fun j => by
    simp only [m, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    linarith [he.1.2 j, he'.1.2 j]⟩
  have hMm : ∀ i, M i (x i) ≤ M i (m i) := fun i => by
    have h := (hconc i).2 (he.1.1 i) (he'.1.1 i) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    calc M i (x i) = (1 / 2 : ℝ) • M i (x i) + (1 / 2 : ℝ) • M i (x' i) := by
          rw [← hv i, smul_eq_mul]; ring
      _ ≤ M i (m i) := h
  have hMk : M k (x k) < M k (m k) := hsq k _ _ (he.1.1 k) (he'.1.1 k) (hu k) (hv k) hk
  have hmpos : ∀ i, 0 < M i (m i) := fun i => (hu i).trans_le (hMm i)
  have hlt : F B M x < F B M m := by
    unfold F
    exact sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (Real.log_le_log (hu i) (hMm i)) (hB i).le)
      ⟨k, Finset.mem_univ k, mul_lt_mul_of_pos_left (Real.log_lt_log (hu k) hMk) (hB k)⟩
  have := eqm_maximises hhom hB he hm hmpos
  linarith

/-- (ii) A one-sided linear bound near `0` pins the derivative. -/
lemma deriv_eq_of_le {φ : ℝ → ℝ} {D c : ℝ} (hd : HasDerivAt φ D 0)
    (hle : ∀ᶠ t in 𝓝 (0 : ℝ), φ t - φ 0 ≤ t * c) : D = c := by
  have hmin : IsLocalMin (fun t => φ 0 + t * c - φ t) 0 := by
    filter_upwards [hle] with t ht
    show φ 0 + 0 * c - φ 0 ≤ φ 0 + t * c - φ t
    linarith
  have hd2 : HasDerivAt (fun t => φ 0 + t * c - φ t) (1 * c - D) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add (φ 0)).sub hd
  have := hmin.hasDerivAt_eq_zero hd2
  linarith

omit [Nonempty ι] in
/-- (iii) The price of an issue is any holder's weighted marginal value. -/
theorem price_formula (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hB : ∀ k, 0 < B k) {D : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (D k z j) 0)
    {x : ι → J → ℝ} {q : J → ℝ} (he : Eqm B M x q) {k : ι} {j : J} (hkj : 0 < x k j) :
    q j = B k * D k (x k) j / M k (x k) := by
  have hu := he.2.2.2.2.1 k
  have hbud := he.2.2.2.1 k
  have hBk := hB k
  have hle : ∀ᶠ t in 𝓝 (0 : ℝ), M k (x k + t • Pi.single j (1 : ℝ)) -
      M k (x k + (0 : ℝ) • Pi.single j (1 : ℝ)) ≤ t * (M k (x k) * q j / B k) := by
    have hnb : Ioo (-(x k j)) (x k j) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hkj
    filter_upwards [hnb] with t ht
    have hzC : x k + t • Pi.single j (1 : ℝ) ∈ (C : Set (J → ℝ)) := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = j
      · subst hi
        rw [Pi.single_eq_same, mul_one]
        linarith [ht.1]
      · rw [Pi.single_eq_of_ne hi, mul_zero, add_zero]
        exact he.1.1 k i
    have hr := ratio_le hhom hB he k hzC
    have hcost : ∑ i, q i * (x k + t • (Pi.single j (1 : ℝ) : J → ℝ)) i = B k + t * q j := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, hbud]
      congr 1
      rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; ring)
        (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
      ring
    rw [hcost, div_le_iff₀ hu] at hr
    have hid : (B k + t * q j) / B k * M k (x k) = M k (x k) + t * (M k (x k) * q j / B k) := by
      rw [add_div, div_self hBk.ne']
      ring
    rw [zero_smul, add_zero]
    linarith
  have hDe := deriv_eq_of_le (hD k (x k) j (he.1.1 k) hkj) hle
  rw [hDe]
  field_simp

omit [Nonempty ι] in
/-- (iv) Equilibrium prices are unique. -/
theorem prices_unique (hhom : ∀ k z (t : ℝ), z ∈ C → 0 < t → M k (t • z) = t * M k z)
    (hconc : ∀ k, ConcaveOn ℝ C (M k)) (hsq : StrictQC M) (hB : ∀ k, 0 < B k)
    {D : ι → (J → ℝ) → J → ℝ}
    (hD : ∀ k z j, z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => M k (z + t • Pi.single j (1 : ℝ))) (D k z j) 0)
    {x x' : ι → J → ℝ} {q q' : J → ℝ} (he : Eqm B M x q) (he' : Eqm B M x' q') : q = q' := by
  have hx := holdings_unique hhom hconc hsq hB he he'
  funext j
  obtain ⟨k, hk⟩ : ∃ k, 0 < x k j := by
    by_contra h
    have hle : ∑ k, x k j ≤ 0 := sum_nonpos fun k _ => not_lt.1 fun hk => h ⟨k, hk⟩
    linarith [he.2.2.1 j]
  have hk' : 0 < x' k j := by rw [← hx]; exact hk
  rw [price_formula hhom hB hD he hk, price_formula hhom hB hD he' hk', hx]

/-! ## Concrete witness and NEGATIVE for `holdings_unique` and `prices_unique`

The witness is one household and one issue (`Fin 1`), `B = 1`,
`M k z = z 0`, `D = 1`, with the equilibrium `x = q = 1` checked in
the proof; `holdings_unique` and `prices_unique` are applied by
name to any two equilibria. In `Fin 1` clearing and the budget
already pin holdings and prices, so no same-dimension NEGATIVE
dropping `hsq` can falsify uniqueness. The NEGATIVE therefore
keeps `B = 1` and the linear value form, expanded to two households
and two issues (`Fin 2`), `M k z = z 0 + z 1`: `hhom`, `hconc`,
`hB`, `he` and `he'` are retained, the named hypothesis `hsq` is
dropped, and the two equilibria `x` (identity holdings) and `x'`
(swapped holdings) at `q = q' = 1` have `x ≠ x'`. Prices remain
unique in the NEGATIVE, as the header notes for the linear case. -/

/-- Non-vacuity witness for `holdings_unique` and `prices_unique`
on the `Fin 1` model above; both headlines are applied by name. -/
theorem prices_unique_witness :
    (∃ x q, Eqm (ι := Fin 1) (J := Fin 1) (fun _ => (1 : ℝ))
      (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x q) ∧
    ∀ x x' q q', Eqm (ι := Fin 1) (J := Fin 1) (fun _ => (1 : ℝ))
        (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x q →
      Eqm (ι := Fin 1) (J := Fin 1) (fun _ => (1 : ℝ)) (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) x' q' →
      x = x' ∧ q = q' := by
  have hhom : ∀ (k : Fin 1) (z : Fin 1 → ℝ) (t : ℝ), z ∈ C → 0 < t →
      (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) k (t • z) = t * (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) k z :=
    fun k z t _ _ => by simp [Pi.smul_apply, smul_eq_mul]
  have hconc : ∀ k : Fin 1, ConcaveOn ℝ (C (J := Fin 1)) ((fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) k) := by
    intro k
    refine ⟨?_, fun z _hz w _hw a b _ha _hb _hab => by
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
    intro z hz w hw a b ha hb _hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hz j)) (mul_nonneg hb (hw j))
  have hsq : StrictQC (ι := Fin 1) (J := Fin 1) (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) := by
    intro k z w _hz _hw _hMz hzw hne
    exfalso
    apply hne
    funext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    exact hzw
  have hB : ∀ k : Fin 1, 0 < (fun _ => (1 : ℝ)) k := fun k => one_pos
  have hD : ∀ (k : Fin 1) (z : Fin 1 → ℝ) (j : Fin 1), z ∈ C → 0 < z j →
      HasDerivAt (fun t : ℝ => (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1)) k (z + t • (Pi.single j (1 : ℝ) : Fin 1 → ℝ)))
        ((fun _ _ _ => (1 : ℝ)) k z j) 0 := by
    intro k z j _hz _hzj
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    show HasDerivAt (fun t : ℝ => (z + t • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)) (0 : Fin 1)) 1 0
    rw [show (fun t : ℝ => (z + t • (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ)) (0 : Fin 1)) =
        fun t => z 0 + t from
      funext fun t => by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]]
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
  have he : Eqm (ι := Fin 1) (J := Fin 1) (fun _ => (1 : ℝ)) (fun (_ : Fin 1) (z : Fin 1 → ℝ) => z (0 : Fin 1))
      (fun _ _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
    refine ⟨⟨fun k j => zero_le_one, fun j => by simp⟩,
      fun j => one_pos, fun j => by simp,
      fun k => by simp, fun k => one_pos,
      fun k z _hz hcost => by simpa [Fin.sum_univ_one] using hcost⟩
  exact ⟨⟨fun _ _ => (1 : ℝ), fun _ => (1 : ℝ), he⟩,
    fun x x' q q' he he' =>
      ⟨holdings_unique (ι := Fin 1) (J := Fin 1) hhom hconc hsq hB he he',
        prices_unique (ι := Fin 1) (J := Fin 1) hhom hconc hsq hB hD he he'⟩⟩

/-- NEGATIVE for `holdings_unique`: two households and two issues,
linear `M k z = z 0 + z 1`, `B = 1`, with `hhom`, `hconc`, `hB`,
`he` and `he'` retained but the named hypothesis `hsq` dropped;
identity and swapped holdings are both equilibria at `q = 1`. -/
theorem holdings_unique_hsq_drop_NEGATIVE :
    (∀ (k : Fin 2) (z : Fin 2 → ℝ) (t : ℝ), z ∈ C → 0 < t →
      (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k (t • z) = t * (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k z) ∧
    (∀ k : Fin 2, ConcaveOn ℝ (C (J := Fin 2)) ((fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) k)) ∧
    ¬ StrictQC (ι := Fin 2) (J := Fin 2) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2)) ∧
    (∀ k : Fin 2, 0 < (fun _ => (1 : ℝ)) k) ∧
    Eqm (ι := Fin 2) (J := Fin 2) (fun _ => (1 : ℝ)) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2))
      (fun (k j : Fin 2) => if j = k then (1 : ℝ) else 0) (fun _ => (1 : ℝ)) ∧
    Eqm (ι := Fin 2) (J := Fin 2) (fun _ => (1 : ℝ)) (fun (_ : Fin 2) (z : Fin 2 → ℝ) => z (0 : Fin 2) + z (1 : Fin 2))
      (fun (k j : Fin 2) => if j = k then (0 : ℝ) else 1) (fun _ => (1 : ℝ)) ∧
    ¬ (fun (k j : Fin 2) => if j = k then (1 : ℝ) else 0) =
      (fun (k j : Fin 2) => if j = k then (0 : ℝ) else 1) := by
  refine ⟨fun k z t _ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring, ?_, ?_,
    fun k => one_pos, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, fun z _hz w _hw a b _ha _hb _hab => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply le_of_eq
      ring⟩
    intro z hz w hw a b ha hb _hab j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hz j)) (mul_nonneg hb (hw j))
  · intro hsq
    have h := hsq (0 : Fin 2) (fun j : Fin 2 => if j = (0 : Fin 2) then (1 : ℝ) else 0)
      (fun j : Fin 2 => if j = (0 : Fin 2) then (0 : ℝ) else 1)
      (fun j => by
        show 0 ≤ if j = (0 : Fin 2) then (1 : ℝ) else 0
        split_ifs <;> norm_num)
      (fun j => by
        show 0 ≤ if j = (0 : Fin 2) then (0 : ℝ) else 1
        split_ifs <;> norm_num)
      (by norm_num) (by norm_num)
      (by
        intro hcon
        have h0 := congrFun hcon (0 : Fin 2)
        norm_num at h0)
    norm_num [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  · have hone : ∀ a : Fin 2, (∑ b, if a = b then (1 : ℝ) else 0) = 1 ∧
        (∑ b, if b = a then (1 : ℝ) else 0) = 1 := fun a =>
      ⟨(Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ a) h)).trans (by simp),
        (Finset.sum_eq_single a (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_univ a) h)).trans (by simp)⟩
    have hval : ∀ k : Fin 2,
        (if (0 : Fin 2) = k then (1 : ℝ) else 0) +
          (if (1 : Fin 2) = k then (1 : ℝ) else 0) = 1 := fun k => by
      rw [← Fin.sum_univ_two (fun j => if j = k then (1 : ℝ) else 0)]
      exact (hone k).2
    refine ⟨⟨fun k j => by
          show 0 ≤ if j = k then (1 : ℝ) else 0
          split_ifs <;> norm_num,
        fun j => le_of_eq (hone j).1⟩,
      fun j => one_pos, fun j => (hone j).1,
      fun k => by
        show (∑ j, (1 : ℝ) * if j = k then (1 : ℝ) else 0) = 1
        simp only [one_mul]
        exact (hone k).2,
      fun k => by
        show (0 : ℝ) < (if (0 : Fin 2) = k then (1 : ℝ) else 0) +
          (if (1 : Fin 2) = k then (1 : ℝ) else 0)
        rw [hval k]
        exact one_pos,
      fun k z _hz hcost => by
        show z (0 : Fin 2) + z (1 : Fin 2) ≤
          (if (0 : Fin 2) = k then (1 : ℝ) else 0) +
            (if (1 : Fin 2) = k then (1 : ℝ) else 0)
        rw [hval k]
        simpa [Fin.sum_univ_two] using hcost⟩
  · have hone : ∀ a : Fin 2, (∑ b, if a = b then (1 : ℝ) else 0) = 1 ∧
        (∑ b, if b = a then (1 : ℝ) else 0) = 1 := fun a =>
      ⟨(Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ a) h)).trans (by simp),
        (Finset.sum_eq_single a (fun b _ hb => by simp [hb])
          (fun h => absurd (Finset.mem_univ a) h)).trans (by simp)⟩
    have hzero : ∀ a : Fin 2, (∑ b, if a = b then (0 : ℝ) else 1) = 1 ∧
        (∑ b, if b = a then (0 : ℝ) else 1) = 1 := fun a => by
      constructor
      · have hsum : (∑ b, if a = b then (0 : ℝ) else 1) =
            ∑ b, (1 - if a = b then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun b _ => by split_ifs <;> norm_num
        rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, (hone a).1]
        norm_num
      · have hsum : (∑ b, if b = a then (0 : ℝ) else 1) =
            ∑ b, (1 - if b = a then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun b _ => by split_ifs <;> norm_num
        rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, (hone a).2]
        norm_num
    have hval' : ∀ k : Fin 2,
        (if (0 : Fin 2) = k then (0 : ℝ) else 1) +
          (if (1 : Fin 2) = k then (0 : ℝ) else 1) = 1 := fun k => by
      rw [← Fin.sum_univ_two (fun j => if j = k then (0 : ℝ) else 1)]
      exact (hzero k).2
    refine ⟨⟨fun k j => by
          show 0 ≤ if j = k then (0 : ℝ) else 1
          split_ifs <;> norm_num,
        fun j => le_of_eq (hzero j).1⟩,
      fun j => one_pos, fun j => (hzero j).1,
      fun k => by
        show (∑ j, (1 : ℝ) * if j = k then (0 : ℝ) else 1) = 1
        simp only [one_mul]
        exact (hzero k).2,
      fun k => by
        show (0 : ℝ) < (if (0 : Fin 2) = k then (0 : ℝ) else 1) +
          (if (1 : Fin 2) = k then (0 : ℝ) else 1)
        rw [hval' k]
        exact one_pos,
      fun k z _hz hcost => by
        show z (0 : Fin 2) + z (1 : Fin 2) ≤
          (if (0 : Fin 2) = k then (0 : ℝ) else 1) +
            (if (1 : Fin 2) = k then (0 : ℝ) else 1)
        rw [hval' k]
        simpa [Fin.sum_univ_two] using hcost⟩
  · intro hcon
    have h0 := congrFun (congrFun hcon (0 : Fin 2)) 0
    norm_num at h0

end PriceUnique

end

#print axioms PriceUnique.holdings_unique
#print axioms PriceUnique.price_formula
#print axioms PriceUnique.prices_unique
#print axioms PriceUnique.prices_unique_witness
#print axioms PriceUnique.holdings_unique_hsq_drop_NEGATIVE
