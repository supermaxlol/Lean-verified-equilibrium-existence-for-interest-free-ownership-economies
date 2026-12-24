import UnifiedConstitution

/-! Stage 833: the numbers of the unified constitution are unique.

**Status: PROVED.**

832 proves that a unified constitution exists but not that it is unique. Here:

(i)   `return_unique`: the self-fulfilling return of 827 is unique. If `R, R' ≥ 1` both solve `(R − 1) S(R) = n`
      and `S(1) > 0`, then `R = R'`. The left side is strictly increasing on `[1, ∞)`: `R − 1` rises and `S` does
      not fall (827 `S_mono`).
(ii)  `numbers_unique`: take two unified constitutions in the sense of 832, with allocations `x, x'`, tests
      `σ, σ'` and returns `R, R'`. Then the cash yield, the foreign share, the guaranteed payout, the home dividend,
      the evidence inflow, the return, the contributions of every household and the fund's inflow are the same in
      both. Two optimal allocations have the same value, two best tests the same inflow, and then (i) applies.
(iii) `alloc_not_unique`, `test_not_unique`: the allocation and the test themselves need not be unique. With two
      energy uses of equal value and one unit of budget, putting the unit in either use is optimal. With
      `α ≡ 0` and `β ≡ 0` every feasible test gives the same inflow.

So everything the members, the investor and the claimants receive is pinned down by the primitives; only the
physical split between equally valued energy uses and the choice between equally good tests are free. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace ConstitutionUnique

variable {H : Type*} [Fintype H]

/-- (i) The self-fulfilling return is unique. -/
theorem return_unique {δ w y : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < y h)
    (hS1 : 0 < IncomeFixedPoint.S δ w y 1) {n R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R')
    (e : (R - 1) * IncomeFixedPoint.S δ w y R = n) (e' : (R' - 1) * IncomeFixedPoint.S δ w y R' = n) :
    R = R' := by
  have key : ∀ a b : ℝ, 1 ≤ a → a < b →
      (a - 1) * IncomeFixedPoint.S δ w y a < (b - 1) * IncomeFixedPoint.S δ w y b := by
    intro a b ha hab
    have hmon := IncomeFixedPoint.S_mono (w := w) hδ hy (lt_of_lt_of_le one_pos ha) hab.le
    have hb1 := IncomeFixedPoint.S_mono (w := w) hδ hy one_pos (ha.trans hab.le)
    have hSb : 0 < IncomeFixedPoint.S δ w y b := hS1.trans_le hb1
    calc (a - 1) * IncomeFixedPoint.S δ w y a ≤ (a - 1) * IncomeFixedPoint.S δ w y b :=
          mul_le_mul_of_nonneg_left hmon (by linarith)
      _ < (b - 1) * IncomeFixedPoint.S δ w y b := mul_lt_mul_of_pos_right (by linarith) hSb
  rcases lt_trichotomy R R' with h | h | h
  · have := key R R' hR h; linarith
  · exact h
  · have := key R' R hR' h; linarith

/-- (ii) The numbers of two unified constitutions agree. -/
theorem numbers_unique {δ w yo : H → ℝ} (hδ : ∀ h, 0 < δ h) (hy : ∀ h, 0 < yo h)
    (hS1 : 0 < IncomeFixedPoint.S δ w yo 1)
    {ι : Type*} [Fintype ι] {cp v : ι → ℝ} {Eg : ℝ} {x x' : ι → ℝ}
    (hx : EnergyAllocation.feasible cp Eg x)
    (hxo : ∀ z, EnergyAllocation.feasible cp Eg z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x)
    (hx' : EnergyAllocation.feasible cp Eg x')
    (hxo' : ∀ z, EnergyAllocation.feasible cp Eg z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x')
    {al be : ℝ → ℝ} {πp D wf B k : ℝ} {σ σ' : ℝ}
    (hσ : σ ∈ GeneralEvidence.feas al B k)
    (hσo : ∀ s ∈ GeneralEvidence.feas al B k, GeneralEvidence.flg πp D wf al be s ≤ GeneralEvidence.flg πp D wf al be σ)
    (hσ' : σ' ∈ GeneralEvidence.feas al B k)
    (hσo' : ∀ s ∈ GeneralEvidence.feas al B k,
      GeneralEvidence.flg πp D wf al be s ≤ GeneralEvidence.flg πp D wf al be σ')
    {δb K0 Q R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R')
    (e : (R - 1) * IncomeFixedPoint.S δ w yo R = GeneralEvidence.flg πp D wf al be σ +
      (1 - Q / ((EnergyAllocation.value v x - δb) * K0)) * ((EnergyAllocation.value v x - δb) * K0))
    (e' : (R' - 1) * IncomeFixedPoint.S δ w yo R' = GeneralEvidence.flg πp D wf al be σ' +
      (1 - Q / ((EnergyAllocation.value v x' - δb) * K0)) * ((EnergyAllocation.value v x' - δb) * K0)) :
    EnergyAllocation.value v x = EnergyAllocation.value v x' ∧
    GeneralEvidence.flg πp D wf al be σ = GeneralEvidence.flg πp D wf al be σ' ∧
    R = R' ∧
    (∀ h, IncomeFixedPoint.ts (δ h) (w h) (yo h) R = IncomeFixedPoint.ts (δ h) (w h) (yo h) R') ∧
    IncomeFixedPoint.S δ w yo R = IncomeFixedPoint.S δ w yo R' := by
  have hv : EnergyAllocation.value v x = EnergyAllocation.value v x' := le_antisymm (hxo' x hx) (hxo x' hx')
  have hf : GeneralEvidence.flg πp D wf al be σ = GeneralEvidence.flg πp D wf al be σ' :=
    le_antisymm (hσo' σ hσ) (hσo σ' hσ')
  rw [← hv, ← hf] at e'
  have hRR := return_unique hδ hy hS1 hR hR' e e'
  subst hRR
  exact ⟨hv, hf, rfl, fun _ => rfl, rfl⟩

/-- (iii) The allocation need not be unique: two uses of equal value, one unit of budget; both corners are optimal. -/
theorem alloc_not_unique :
    let cp : Fin 2 → ℝ := fun _ => 1
    let v : Fin 2 → ℝ := fun _ => 1
    let x : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    let x' : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
    x ≠ x' ∧ EnergyAllocation.feasible cp 1 x ∧ EnergyAllocation.feasible cp 1 x' ∧
      (∀ z, EnergyAllocation.feasible cp 1 z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x) ∧
      (∀ z, EnergyAllocation.feasible cp 1 z → EnergyAllocation.value v z ≤ EnergyAllocation.value v x') := by
  intro cp v x x'
  have hvx : EnergyAllocation.value v x = 1 := by simp [EnergyAllocation.value, x, v]
  have hvx' : EnergyAllocation.value v x' = 1 := by simp [EnergyAllocation.value, x', v, Fin.sum_univ_two]
  have hz : ∀ z, EnergyAllocation.feasible cp 1 z → EnergyAllocation.value v z ≤ 1 := fun z hz => by
    have := hz.2
    simpa [EnergyAllocation.value, v] using this
  refine ⟨fun h => by simpa [x, x'] using congrFun h 0, ⟨fun i => ?_, ?_⟩, ⟨fun i => ?_, ?_⟩,
    fun z h => (hz z h).trans hvx.ge, fun z h => (hz z h).trans hvx'.ge⟩
  · fin_cases i <;> simp [x, cp]
  · simp [x]
  · fin_cases i <;> simp [x', cp]
  · simp [x', Fin.sum_univ_two]

/-- (iii) The test need not be unique: with no errors every test gives the same inflow. -/
theorem test_not_unique (πp D wf : ℝ) (σ σ' : ℝ) :
    GeneralEvidence.flg πp D wf (fun _ => 0) (fun _ => 0) σ =
      GeneralEvidence.flg πp D wf (fun _ => 0) (fun _ => 0) σ' := by
  simp [GeneralEvidence.flg]

#print axioms ConstitutionUnique.return_unique
#print axioms ConstitutionUnique.numbers_unique
#print axioms ConstitutionUnique.alloc_not_unique
#print axioms ConstitutionUnique.test_not_unique

/-- Witness (Stage 833): `numbers_unique` applied by name at two households
(`δ = 1`, `w = 2`, `yo = 1`, so `S(1) = 1` and `S(2) = 3 / 2`), two energy
uses (`cp = v = 1`, budget `1`, allocation `x = x' = ![1, 0]`), zero evidence
functions with `πp = 1`, `D = 3 / 2`, `wf = 0`, `B = k = 1`, tests
`σ = σ' = 0`, `δb = 0`, `K0 = Q = 1` and returns `R = R' = 2`. -/
theorem numbers_unique_witness :
    EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] =
      EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] ∧
    GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 =
      GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 ∧
    (2 : ℝ) = 2 ∧
    (∀ h : Bool, IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
        ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2 =
      IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
        ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2) ∧
    IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
        (fun _ : Bool => (1 : ℝ)) 2 =
      IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
        (fun _ : Bool => (1 : ℝ)) 2 := by
  have hts1 : IncomeFixedPoint.ts 1 2 1 1 = 1 / 2 := by
    unfold IncomeFixedPoint.ts
    rw [max_eq_right (by norm_num)]
    norm_num
  have hts2 : IncomeFixedPoint.ts 1 2 1 2 = 3 / 4 := by
    unfold IncomeFixedPoint.ts
    rw [max_eq_right (by norm_num)]
    norm_num
  have hS1 : 0 < IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
      (fun _ : Bool => (1 : ℝ)) 1 := by
    unfold IncomeFixedPoint.S
    rw [Fintype.sum_bool]
    show 0 < IncomeFixedPoint.ts 1 2 1 1 + IncomeFixedPoint.ts 1 2 1 1
    rw [hts1]
    norm_num
  have hS2 : IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
      (fun _ : Bool => (1 : ℝ)) 2 = 3 / 2 := by
    unfold IncomeFixedPoint.S
    rw [Fintype.sum_bool]
    show IncomeFixedPoint.ts 1 2 1 2 + IncomeFixedPoint.ts 1 2 1 2 = 3 / 2
    rw [hts2]
    norm_num
  have hvx : EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] = 1 := by
    norm_num [EnergyAllocation.value, Fin.sum_univ_two]
  have hx : EnergyAllocation.feasible (fun _ : Fin 2 => (1 : ℝ)) 1 ![(1 : ℝ), 0] := by
    refine ⟨fun i => ?_, by norm_num [Fin.sum_univ_two]⟩
    fin_cases i
    · norm_num
    · norm_num
  have hxo : ∀ z : Fin 2 → ℝ, EnergyAllocation.feasible (fun _ : Fin 2 => (1 : ℝ)) 1 z →
      EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) z ≤
        EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] := by
    intro z hz
    have hvz : EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) z = ∑ i, z i := by
      simp [EnergyAllocation.value]
    rw [hvx, hvz]
    exact hz.2
  have hσ : (0 : ℝ) ∈ GeneralEvidence.feas (fun _ : ℝ => (0 : ℝ)) 1 1 := by
    refine ⟨⟨le_rfl, by norm_num⟩, ?_⟩
    norm_num
  have hσo : ∀ s : ℝ, s ∈ GeneralEvidence.feas (fun _ : ℝ => (0 : ℝ)) 1 1 →
      GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) s ≤
        GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 := by
    intro s _hs
    norm_num [GeneralEvidence.flg]
  have he : (2 - 1) * IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ))
        (fun _ : Bool => (2 : ℝ)) (fun _ : Bool => (1 : ℝ)) 2 =
      GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 +
        (1 - 1 / ((EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] - 0) * 1)) *
          ((EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] - 0) * 1) := by
    rw [hS2, hvx]
    norm_num [GeneralEvidence.flg]
  exact numbers_unique (H := Bool) (δ := fun _ : Bool => (1 : ℝ))
    (w := fun _ : Bool => (2 : ℝ)) (yo := fun _ : Bool => (1 : ℝ))
    (fun _ => one_pos) (fun _ => one_pos) hS1
    (ι := Fin 2) (cp := fun _ : Fin 2 => (1 : ℝ)) (v := fun _ : Fin 2 => (1 : ℝ))
    (Eg := 1) (x := ![(1 : ℝ), 0]) hx hxo (x' := ![(1 : ℝ), 0]) hx hxo
    (al := fun _ : ℝ => (0 : ℝ)) (be := fun _ : ℝ => (0 : ℝ))
    (πp := 1) (D := 3 / 2) (wf := 0) (B := 1) (k := 1) (σ := 0) hσ hσo (σ' := 0) hσ hσo
    (δb := 0) (K0 := 1) (Q := 1) (R := 2) (R' := 2)
    (by norm_num) (by norm_num) he he

/-- NEGATIVE (Stage 833): the same primitives, but the first allocation is
`x = ![0, 0]` instead of `![1, 0]`, dropping the single named hypothesis
`hxo` (optimality of `x`); feasibility, the second allocation's optimality,
the tests and both return equations still hold. The headline conclusion is
then false, since `value v x = 0 ≠ 1 = value v x'`. -/
theorem numbers_unique_NEGATIVE :
    ¬ (EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(0 : ℝ), 0] =
        EnergyAllocation.value (fun _ : Fin 2 => (1 : ℝ)) ![(1 : ℝ), 0] ∧
      GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 =
        GeneralEvidence.flg 1 (3 / 2) 0 (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ)) 0 ∧
      (2 : ℝ) = 2 ∧
      (∀ h : Bool, IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
          ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2 =
        IncomeFixedPoint.ts ((fun _ : Bool => (1 : ℝ)) h)
          ((fun _ : Bool => (2 : ℝ)) h) ((fun _ : Bool => (1 : ℝ)) h) 2) ∧
      IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
          (fun _ : Bool => (1 : ℝ)) 2 =
        IncomeFixedPoint.S (fun _ : Bool => (1 : ℝ)) (fun _ : Bool => (2 : ℝ))
          (fun _ : Bool => (1 : ℝ)) 2) := by
  intro h
  have h1 := h.1
  norm_num [EnergyAllocation.value, Fin.sum_univ_two] at h1

#print axioms ConstitutionUnique.numbers_unique_witness
#print axioms ConstitutionUnique.numbers_unique_NEGATIVE

end ConstitutionUnique
