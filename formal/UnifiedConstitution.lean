import JointConstitution
import EnergyConstitution

/-! Stage 832: 830 and 831 in one theorem, with the cash yield and the foreign share derived.

**Status: PROVED.**

831 took the energy project's cash yield `y`, the foreign share `β` and the members' contributions `S` as given, and
830 did not contain the energy project. Here one statement has:

* the cash yield `y` per unit of capacity is the value of the optimal energy allocation (815): the allocation `x` is
  feasible and no feasible allocation is worth more;
* the foreign share is the least share that gives the investor its required receipt `Q` from the guaranteed payout
  `M = (y − δ̄) K₀` (813): `β* = Q / M`, and every share giving at least `Q` is at least `β*`;
* the fund's net productive inflow is the evidence term of 830 plus the guaranteed home energy dividend
  `D_f = (1 − β*) M`, and the return `R*` solves `(R* − 1) S(R*) = n` with that inflow, so contributions are chosen
  at a return that includes the energy dividend (827);
* the test, the tranche price and the constitution are as in 830; capacity, dividend and claims evolve date by date
  as in 831.

`unified_constitution` proves all of these at once.

Primitives (stated, not derived): endowments, patiences and other income of households; production `g, A, c` and the
seller's patience; the evidence technology `α, β` and the claim parameters; the energy uses' capacities, values per
unit of capacity and the energy budget; the depreciation bound `δ̄` and starting capacity `K₀`; the investor's required
receipt `Q`; the claims bound `Lmax`, a reserve `T > 0` and the every-path payment criterion (829).

Not claimed: uniqueness; the welfare optimality of `σ*` with other income (830); prices and exchange rates (values
per unit are given); market clearing across funds; a transition between steady states. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace UnifiedConstitution
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium

theorem unified_constitution
    {H : Type*} [Fintype H] [Nonempty H] {δ wv yo : H → ℝ} (hδ : ∀ h, 0 < δ h) (hδ1 : ∀ h, δ h < 1)
    (hw : ∀ h, 0 < wv h) (hy : ∀ h, 0 < yo h)
    {al be : ℝ → ℝ} (hal : Continuous al) (hbe : Continuous be) {πp wf B k : ℝ} (h1 : al 1 * (B + k) ≤ k)
    {g A c δs : ℝ} (hg : 0 < g) (hAc : c < A) (hs0 : 0 ≤ δs) (hsf : δs < UnanimousTranche.dmin δ)
    (hS1 : 0 < IncomeFixedPoint.S δ wv yo 1)
    (hcap : TrancheFromProduction.val δs (TrancheFromProduction.D g A c) ≤ IncomeFixedPoint.S δ wv yo 1)
    (hn1 : 0 ≤ GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be 1)
    {ι : Type*} [Fintype ι] {cp v : ι → ℝ} {Eg : ℝ} (hcp : ∀ i, 0 ≤ cp i) (hEg : 0 ≤ Eg)
    {z : ι → ℝ} (hz : EnergyAllocation.feasible cp Eg z)
    {δb K0 Q : ℝ} {δt : ℕ → ℝ} (hδb0 : 0 ≤ δb) (hzδ : δb < EnergyAllocation.value v z) (hK0 : 0 < K0)
    (hδt : ∀ t, δt t ≤ δb) (hQ0 : 0 ≤ Q) (hQz : Q ≤ (EnergyAllocation.value v z - δb) * K0)
    {Lmax T : ℝ} (hL : 0 < Lmax) (hLS : Lmax < IncomeFixedPoint.S δ wv yo 1) (hT : 0 < T) :
    let D := TrancheFromProduction.D g A c
    ∃ x, EnergyAllocation.feasible cp Eg x ∧
      (∀ x', EnergyAllocation.feasible cp Eg x' → EnergyAllocation.value v x' ≤ EnergyAllocation.value v x) ∧
    let y := EnergyAllocation.value v x
    let M := (y - δb) * K0
    let β := Q / M
    -- the least foreign share
    (0 ≤ β ∧ β ≤ 1 ∧ β * M = Q ∧ ∀ β', Q ≤ β' * M → β ≤ β') ∧
    ∃ σs ∈ GeneralEvidence.feas al B k, ∃ R, 1 ≤ R ∧
      let fl := GeneralEvidence.flg πp D wf al be σs
      let Df := (1 - β) * M
      let n := fl + Df
      let S := IncomeFixedPoint.S δ wv yo R
      let I := S + fl + Df
      let P := TrancheFromProduction.pstar (TrancheFromProduction.val δs D)
        (TrancheFromProduction.val (UnanimousTranche.dmin δ) D) S
      let K := ObsolescenceReserve.Kown y (δb / y) δt K0
      let Dt : ℕ → ℝ := fun t => (1 - β) * ((1 - δb / y) * y * K t)
      -- evidence
      ClaimsIncentive.gain (1 - al σs) B k ≤ 0 ∧
      (∀ σ ∈ GeneralEvidence.feas al B k, GeneralEvidence.flg πp D wf al be σ ≤ fl) ∧
      -- contributions at the return that includes the energy dividend
      (R - 1) * S = n ∧
      (∀ h, ∀ τ, 0 ≤ τ → τ < wv h →
        IncomeFixedPoint.U (δ h) (wv h) (yo h) R τ
          ≤ IncomeFixedPoint.U (δ h) (wv h) (yo h) R (IncomeFixedPoint.ts (δ h) (wv h) (yo h) R)) ∧
      -- the tranche
      TrancheFromProduction.val δs D ≤ P ∧ P ≤ S ∧
      (∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (yo h) R / S * TrancheFromProduction.val (δ h) D
        - IncomeFixedPoint.ts (δ h) (wv h) (yo h) R / S * P) ∧
      -- the energy state
      (∀ t, K0 ≤ K t) ∧ (∀ t, Df ≤ Dt t) ∧
      -- the constitution, date by date
      fund (kh Lmax T) I (rh I Lmax T) = I + T ∧ capc I (rh I Lmax T) (kh Lmax T) = Lmax ∧
      ReserveChoice.covers Lmax Lmax T ∧
      (∀ C T', 0 ≤ T' → ReserveChoice.covers Lmax C T' → I - C ≤ I - Lmax) ∧
      (∀ t, pay (kh Lmax T) I (rh I Lmax T) + (Dt t - Df) = S + fl + Dt t - Lmax ∧
        I - Lmax ≤ pay (kh Lmax T) I (rh I Lmax T) + (Dt t - Df)) ∧
      (∀ Rv : ℝ, 0 ≤ Rv → ShockIncidence.shortfall (β * Rv) Rv = 0) := by
  intro D
  obtain ⟨x, hx, hopt⟩ := EnergyAllocation.opt_exists (v := v) hcp hEg
  refine ⟨x, hx, hopt, ?_⟩
  intro y M β
  have hyz : EnergyAllocation.value v z ≤ y := hopt z hz
  have hy0 : 0 < y := by linarith
  have hyδ : δb ≤ y := by linarith
  have hM : 0 < M := mul_pos (by linarith) hK0
  have hQM : Q ≤ M := hQz.trans (mul_le_mul_of_nonneg_right (by linarith) hK0.le)
  have hβ0 : 0 ≤ β := div_nonneg hQ0 hM.le
  have hβ1 : β ≤ 1 := (div_le_one hM).2 hQM
  have hβM : β * M = Q := div_mul_cancel₀ Q hM.ne'
  refine ⟨⟨hβ0, hβ1, hβM, fun β' hβ' => (div_le_iff₀ hM).2 hβ'⟩, ?_⟩
  obtain ⟨σs, hσ, hmax⟩ := GeneralEvidence.best_exists (π := πp) (d := D) (w := wf) hal hbe h1
  have hfl : 0 ≤ GeneralEvidence.flg πp D wf al be σs := hn1.trans (hmax 1 (GeneralEvidence.one_mem h1))
  have hDf : 0 ≤ (1 - β) * M := mul_nonneg (by linarith) hM.le
  obtain ⟨R, hRI, hRe⟩ := IncomeFixedPoint.fixed_point (w := wv) hδ hy (add_nonneg hfl hDf) hS1
  refine ⟨σs, hσ, R, hRI.1, ?_⟩
  intro fl Df n S I P K Dt
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hRI.1
  have hSR : IncomeFixedPoint.S δ wv yo 1 ≤ S := IncomeFixedPoint.S_mono (w := wv) hδ hy one_pos hRI.1
  have hS : 0 < S := hS1.trans_le hSR
  have hcapR : TrancheFromProduction.val δs D ≤ S := hcap.trans hSR
  have hsh : ∀ h, 0 ≤ IncomeFixedPoint.ts (δ h) (wv h) (yo h) R / S := fun h =>
    div_nonneg (IncomeFixedPoint.ts_mem (hδ h) (hw h) hR0 (hy h)).1 hS.le
  have ut := UnanimousTranche.unanimous_trade hδ1 hsh hg hAc hs0 hsf hcapR
  have hLI : Lmax < I := by
    show Lmax < S + GeneralEvidence.flg πp D wf al be σs + (1 - β) * M
    linarith
  have ec := EnergyConstitution.energy_constitution (S := S + fl) (K0 := K0) (δ := δt) (T := T)
    hy0 hyδ hK0.le hδt hβ0 hβ1 hL hT hLI
  obtain ⟨hK, hD, hf, hc, hcov, hpay, hsf'⟩ := ec
  have bw := ReserveChoice.best_worst_case (I := I) hL.le
  exact ⟨GeneralEvidence.ic_on.2 hσ.2, hmax, hRe,
    fun h τ h0 h1 => IncomeFixedPoint.optimal_y (hδ h) (hw h) hR0 (hy h) h0 h1,
    ut.1, ut.2.1, ut.2.2, hK, hD, hf, hc, hcov, bw.2.1, hpay, hsf'⟩

#print axioms UnifiedConstitution.unified_constitution

/-- Witness (Stage 832): `unified_constitution` applied by name at the
concrete two-household, two-energy-use primitives of
`formal/Witness832.lean`: patiences `![1 / 2, 3 / 4]`, wealth
`![4, 4]`, other income `![1 / 4, 1 / 4]`, evidence functions
`σ / 4` and `σ / 2`, production `g = 1`, `A = 2`, `c = 1`, seller
patience `1 / 4`, energy capacities `![1, 1]`, values `![3, 2]`,
budget `1`, reference allocation `![1, 0]`, obsolescence bound
`δb = 1`, initial capacity `K0 = 2`, required receipt `Q = 2`,
depreciation path constantly `1 / 2`, claims bound `Lmax = 1` and
reserve `T = 1`. Every named hypothesis is discharged at these
parameters and the full headline conclusion is exported. -/
theorem unified_constitution_witness :
    let D : ℝ := TrancheFromProduction.D 1 2 1
    ∃ x : Fin 2 → ℝ,
      EnergyAllocation.feasible (![(1 : ℝ), 1] : Fin 2 → ℝ) 1 x ∧
      (∀ x' : Fin 2 → ℝ,
        EnergyAllocation.feasible (![(1 : ℝ), 1] : Fin 2 → ℝ) 1 x' →
        EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x' ≤
          EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x) ∧
    let y : ℝ := EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x
    let M : ℝ := (y - 1) * 2
    let β : ℝ := 2 / M
    (0 ≤ β ∧ β ≤ 1 ∧ β * M = 2 ∧ ∀ β' : ℝ, 2 ≤ β' * M → β ≤ β') ∧
    ∃ σs ∈ GeneralEvidence.feas (fun (σ : ℝ) => σ / 4) 1 1, ∃ R : ℝ, 1 ≤ R ∧
      let fl : ℝ := GeneralEvidence.flg (1 / 2) D 1 (fun (σ : ℝ) => σ / 4)
        (fun (σ : ℝ) => σ / 2) σs
      let Df : ℝ := (1 - β) * M
      let n : ℝ := fl + Df
      let S : ℝ := IncomeFixedPoint.S (![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ)
        (![(4 : ℝ), 4] : Fin 2 → ℝ) (![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ) R
      let I : ℝ := S + fl + Df
      let P : ℝ := TrancheFromProduction.pstar (TrancheFromProduction.val (1 / 4) D)
        (TrancheFromProduction.val
          (UnanimousTranche.dmin (![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ)) D) S
      let K : ℕ → ℝ := ObsolescenceReserve.Kown y (1 / y)
        (fun (_ : ℕ) => (1 : ℝ) / 2) 2
      let Dt : ℕ → ℝ := fun (t : ℕ) => (1 - β) * ((1 - 1 / y) * y * K t)
      ClaimsIncentive.gain (1 - σs / 4) 1 1 ≤ 0 ∧
      (∀ σ : ℝ, σ ∈ GeneralEvidence.feas (fun (σ : ℝ) => σ / 4) 1 1 →
        GeneralEvidence.flg (1 / 2) D 1 (fun (σ : ℝ) => σ / 4)
          (fun (σ : ℝ) => σ / 2) σ ≤ fl) ∧
      (R - 1) * S = n ∧
      (∀ h : Fin 2, ∀ τ : ℝ, 0 ≤ τ → τ < (![(4 : ℝ), 4] : Fin 2 → ℝ) h →
        IncomeFixedPoint.U ((![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ) h)
            ((![(4 : ℝ), 4] : Fin 2 → ℝ) h)
            ((![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ) h) R τ
          ≤ IncomeFixedPoint.U ((![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ) h)
            ((![(4 : ℝ), 4] : Fin 2 → ℝ) h)
            ((![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ) h) R
            (IncomeFixedPoint.ts ((![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ) h)
              ((![(4 : ℝ), 4] : Fin 2 → ℝ) h)
              ((![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ) h) R)) ∧
      TrancheFromProduction.val (1 / 4) D ≤ P ∧ P ≤ S ∧
      (∀ h : Fin 2,
        0 ≤ IncomeFixedPoint.ts ((![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ) h)
            ((![(4 : ℝ), 4] : Fin 2 → ℝ) h)
            ((![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ) h) R / S
          * TrancheFromProduction.val ((![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ) h) D
        - IncomeFixedPoint.ts ((![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ) h)
            ((![(4 : ℝ), 4] : Fin 2 → ℝ) h)
            ((![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ) h) R / S * P) ∧
      (∀ (t : ℕ), (2 : ℝ) ≤ K t) ∧ (∀ (t : ℕ), Df ≤ Dt t) ∧
      fund (kh 1 1) I (rh I 1 1) = I + 1 ∧
      capc I (rh I 1 1) (kh 1 1) = 1 ∧
      ReserveChoice.covers 1 1 1 ∧
      (∀ C T' : ℝ, 0 ≤ T' → ReserveChoice.covers 1 C T' → I - C ≤ I - 1) ∧
      (∀ (t : ℕ), pay (kh 1 1) I (rh I 1 1) + (Dt t - Df) = S + fl + Dt t - 1 ∧
        I - 1 ≤ pay (kh 1 1) I (rh I 1 1) + (Dt t - Df)) ∧
      (∀ Rv : ℝ, 0 ≤ Rv → ShockIncidence.shortfall (β * Rv) Rv = 0) := by
  have hS : (1 : ℝ) < IncomeFixedPoint.S (![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ)
      (![(4 : ℝ), 4] : Fin 2 → ℝ) (![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ) 1 := by
    rw [JointConstitution.S_one_wit]; norm_num
  exact unified_constitution
    (H := Fin 2) (δ := (![(1 : ℝ) / 2, 3 / 4] : Fin 2 → ℝ))
    (wv := (![(4 : ℝ), 4] : Fin 2 → ℝ))
    (yo := (![(1 : ℝ) / 4, 1 / 4] : Fin 2 → ℝ))
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (al := fun (σ : ℝ) => σ / 4) (be := fun (σ : ℝ) => σ / 2)
    (by continuity) (by continuity)
    (πp := 1 / 2) (wf := 1) (B := 1) (k := 1) (by norm_num)
    (g := 1) (A := 2) (c := 1) (δs := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [JointConstitution.dmin_wit]; norm_num)
    (by linarith)
    (by
      simp only [TrancheFromProduction.val, TrancheFromProduction.D,
        TrancheFromProduction.pistar]
      rw [JointConstitution.S_one_wit]; norm_num)
    (by simp [GeneralEvidence.flg, TrancheFromProduction.D,
      TrancheFromProduction.pistar]; norm_num)
    (ι := Fin 2) (cp := (![(1 : ℝ), 1] : Fin 2 → ℝ))
    (v := (![(3 : ℝ), 2] : Fin 2 → ℝ)) (Eg := 1)
    (by intro i; fin_cases i <;> norm_num) (by norm_num)
    (z := (![(1 : ℝ), 0] : Fin 2 → ℝ))
    (by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_two])
    (δb := 1) (K0 := 2) (Q := 2) (δt := fun (_ : ℕ) => (1 : ℝ) / 2)
    (by norm_num)
    (by norm_num [EnergyAllocation.value, Fin.sum_univ_two])
    (by norm_num)
    (by intro t; norm_num)
    (by norm_num)
    (by norm_num [EnergyAllocation.value, Fin.sum_univ_two])
    (Lmax := 1) (T := 1) (by norm_num) hS (by norm_num)

/-- NEGATIVE (Stage 832): the same primitives with required receipt
`Q = 100` instead of `2`, dropping the single named hypothesis
`hQz` (`Q ≤ (value v z - δb) * K0`). The least-share leg of the
headline conclusion is then false: any feasible optimal allocation
has value `y ≤ 3`, so `M = (y - 1) * 2 ≤ 4`, while the conclusion
demands a share `β ∈ [0, 1]` with `β * M = 100`. -/
theorem unified_constitution_NEGATIVE :
    ¬ (∃ x : Fin 2 → ℝ,
        EnergyAllocation.feasible (![(1 : ℝ), 1] : Fin 2 → ℝ) 1 x ∧
        (∀ x' : Fin 2 → ℝ,
          EnergyAllocation.feasible (![(1 : ℝ), 1] : Fin 2 → ℝ) 1 x' →
          EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x' ≤
            EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x) ∧
        let y : ℝ := EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x
        let M : ℝ := (y - 1) * 2
        let β : ℝ := 100 / M
        (0 ≤ β ∧ β ≤ 1 ∧ β * M = 100 ∧
          ∀ β' : ℝ, 100 ≤ β' * M → β ≤ β')) := by
  rintro ⟨x, hx, _hopt, hβ0, hβ1, hβM, _hmin⟩
  obtain ⟨hxnn, hxsum⟩ := hx
  have hx0 := (hxnn 0).1
  have hx1 := (hxnn 1).1
  rw [Fin.sum_univ_two] at hxsum
  have hy : EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x ≤ 3 := by
    simp only [EnergyAllocation.value, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hMpos : 0 < (EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2 := by
    by_contra h
    replace h : (EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2 ≤ 0 :=
      not_lt.1 h
    have hnonpos : (100 : ℝ) /
        ((EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2)
        * ((EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ0 h
    rw [hβM] at hnonpos
    norm_num at hnonpos
  have hMle : (EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2 ≤ 4 := by
    linarith
  have hβMle : (100 : ℝ) /
      ((EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2)
      * ((EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2)
      ≤ (EnergyAllocation.value (![(3 : ℝ), 2] : Fin 2 → ℝ) x - 1) * 2 :=
    mul_le_of_le_one_left hMpos.le hβ1
  rw [hβM] at hβMle
  linarith

#print axioms UnifiedConstitution.unified_constitution_witness
#print axioms UnifiedConstitution.unified_constitution_NEGATIVE

end UnifiedConstitution
