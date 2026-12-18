/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import UnifiedConstitution

/-! Stage 832 capstone witness + NEGATIVE (PARTIAL witness module; counts unchanged 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL; no label upgraded).

Headline: `UnifiedConstitution.unified_constitution`, whose hypotheses are
~25 named inequalities about supplied primitives.  Witness: concrete
two-household / two-energy-use primitives satisfying *every* hypothesis
(each discharged by computation from the definitions of `S`, `D`, `val`,
`dmin`, `flg`, `feasible`, `value`), with the headline applied.  Key numbers:
`S δ wv yo 1 = 7/6 + 11/7 > 1`, `D 1 2 1 = 1/2`, `val (1/4) (1/2) = 2/3`,
`dmin ![1/2, 3/4] = 1/2`, `flg (1/2) (1/2) 1 (·/4) (·/2) 1 = 0`,
energy value of `z = ![1, 0]` is `3 > δb = 1`, `Q = 2 ≤ (3 - 1) * 2`.

NEGATIVE: same primitives with `Q = 100`, dropping the named hypothesis
`hQz : Q ≤ (value v z - δb) * K0`.  The headline conclusion is then false:
any feasible optimal allocation has value `y ≤ 3` (capacities 1, budget 1,
values ![3, 2]), so `M = (y - 1) * 2 ≤ 4`, while the conclusion demands a
share `β ∈ [0, 1]` with `β * M = 100`. -/

open Finset

namespace CapstoneWitness832

/-- Aggregate contributions at return 1 for the witness households:
`ts (1/2) 4 (1/4) 1 + ts (3/4) 4 (1/4) 1 = 7/6 + 11/7`. -/
theorem S_one : IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] 1
    = 7 / 6 + 11 / 7 := by
  simp [IncomeFixedPoint.S, IncomeFixedPoint.ts, Fin.sum_univ_two]
  norm_num

theorem dmin_wit : UnanimousTranche.dmin ![1 / 2, 3 / 4] = 1 / 2 := by
  apply le_antisymm
  · have h := UnanimousTranche.dmin_le ![1 / 2, 3 / 4] 0
    norm_num at h ⊢
    exact h
  · obtain ⟨h, hh⟩ := UnanimousTranche.dmin_mem ![1 / 2, 3 / 4]
    fin_cases h <;> norm_num at hh ⊢ <;> linarith

/-- **Witness.** Every hypothesis of `unified_constitution` at concrete
primitives, and its full conclusion, by applying the headline. -/
theorem witness_unified_constitution :
    let D := TrancheFromProduction.D 1 2 1
    ∃ x, EnergyAllocation.feasible ![1, 1] 1 x ∧
      (∀ x', EnergyAllocation.feasible ![1, 1] 1 x' →
        EnergyAllocation.value ![3, 2] x' ≤ EnergyAllocation.value ![3, 2] x) ∧
    let y := EnergyAllocation.value ![3, 2] x
    let M := (y - 1) * 2
    let β := 2 / M
    (0 ≤ β ∧ β ≤ 1 ∧ β * M = 2 ∧ ∀ β', 2 ≤ β' * M → β ≤ β') ∧
    ∃ σs ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1, ∃ R, 1 ≤ R ∧
      let fl := GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4) (fun σ => σ / 2) σs
      let Df := (1 - β) * M
      let n := fl + Df
      let S := IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R
      let I := S + fl + Df
      let P := TrancheFromProduction.pstar (TrancheFromProduction.val (1 / 4) D)
        (TrancheFromProduction.val (UnanimousTranche.dmin ![1 / 2, 3 / 4]) D) S
      let K := ObsolescenceReserve.Kown y (1 / y) (fun _ => 1 / 2) 2
      let Dt : ℕ → ℝ := fun t => (1 - β) * ((1 - 1 / y) * y * K t)
      ClaimsIncentive.gain (1 - σs / 4) 1 1 ≤ 0 ∧
      (∀ σ ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1,
        GeneralEvidence.flg (1 / 2) D 1 (fun σ => σ / 4) (fun σ => σ / 2) σ ≤ fl) ∧
      (R - 1) * S = n ∧
      (∀ h, ∀ τ, 0 ≤ τ → τ < ![4, 4] h →
        IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R τ
          ≤ IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R
            (IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R)) ∧
      TrancheFromProduction.val (1 / 4) D ≤ P ∧ P ≤ S ∧
      (∀ h, 0 ≤ IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R / S
          * TrancheFromProduction.val (![1 / 2, 3 / 4] h) D
        - IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R / S * P) ∧
      (∀ t, 2 ≤ K t) ∧ (∀ t, Df ≤ Dt t) ∧
      SustainablePayout.fund (ConstitutionEquilibrium.kh 1 1) I
          (ConstitutionEquilibrium.rh I 1 1) = I + 1 ∧
      ClaimsIncentive.capc I (ConstitutionEquilibrium.rh I 1 1)
          (ConstitutionEquilibrium.kh 1 1) = 1 ∧
      ReserveChoice.covers 1 1 1 ∧
      (∀ C T', 0 ≤ T' → ReserveChoice.covers 1 C T' → I - C ≤ I - 1) ∧
      (∀ t, SustainablePayout.pay (ConstitutionEquilibrium.kh 1 1) I
            (ConstitutionEquilibrium.rh I 1 1) + (Dt t - Df) = S + fl + Dt t - 1 ∧
        I - 1 ≤ SustainablePayout.pay (ConstitutionEquilibrium.kh 1 1) I
            (ConstitutionEquilibrium.rh I 1 1) + (Dt t - Df)) ∧
      (∀ Rv : ℝ, 0 ≤ Rv → ShockIncidence.shortfall (β * Rv) Rv = 0) := by
  have hS : (1 : ℝ) < IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] 1 := by
    rw [S_one]; norm_num
  exact UnifiedConstitution.unified_constitution
    (H := Fin 2) (δ := ![1 / 2, 3 / 4]) (wv := ![4, 4]) (yo := ![1 / 4, 1 / 4])
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (by intro h; fin_cases h <;> norm_num)
    (al := fun σ => σ / 4) (be := fun σ => σ / 2)
    (by continuity) (by continuity)
    (πp := 1 / 2) (wf := 1) (B := 1) (k := 1) (by norm_num)
    (g := 1) (A := 2) (c := 1) (δs := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [dmin_wit]; norm_num)
    (by linarith)
    (by
      simp only [TrancheFromProduction.val, TrancheFromProduction.D,
        TrancheFromProduction.pistar]
      rw [S_one]; norm_num)
    (by simp [GeneralEvidence.flg, TrancheFromProduction.D,
      TrancheFromProduction.pistar]; norm_num)
    (ι := Fin 2) (cp := ![1, 1]) (v := ![3, 2]) (Eg := 1)
    (by intro i; fin_cases i <;> norm_num) (by norm_num)
    (z := ![1, 0])
    (by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_two])
    (δb := 1) (K0 := 2) (Q := 2) (δt := fun _ => 1 / 2)
    (by norm_num)
    (by norm_num [EnergyAllocation.value, Fin.sum_univ_two])
    (by norm_num)
    (by intro t; norm_num)
    (by norm_num)
    (by norm_num [EnergyAllocation.value, Fin.sum_univ_two])
    (Lmax := 1) (T := 1) (by norm_num) hS (by norm_num)

/-- **NEGATIVE (drops `hQz`).** Same primitives, `Q = 100` instead of `2`:
the least-share conclusion `β ∈ [0,1]`, `β * M = Q` is impossible because
optimal energy value `y ≤ 3` forces `M = (y - 1) * 2 ≤ 4`. -/
theorem unified_constitution_NEGATIVE :
    ¬ (∃ x, EnergyAllocation.feasible ![1, 1] 1 x ∧
        (∀ x', EnergyAllocation.feasible ![1, 1] 1 x' →
          EnergyAllocation.value ![3, 2] x' ≤ EnergyAllocation.value ![3, 2] x) ∧
        let y := EnergyAllocation.value ![3, 2] x
        let M := (y - 1) * 2
        let β := 100 / M
        (0 ≤ β ∧ β ≤ 1 ∧ β * M = 100 ∧ ∀ β', 100 ≤ β' * M → β ≤ β')) := by
  rintro ⟨x, hx, _hopt, hβ0, hβ1, hβM, _hmin⟩
  obtain ⟨hxnn, hxsum⟩ := hx
  have hx0 := (hxnn 0).1
  have hx1 := (hxnn 1).1
  rw [Fin.sum_univ_two] at hxsum
  have hy : EnergyAllocation.value ![3, 2] x ≤ 3 := by
    simp only [EnergyAllocation.value, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  -- M = (y - 1) * 2 ≤ 4 and β * M = 100 with 0 ≤ β ≤ 1 forces M ≥ 100.
  have hMpos : 0 < (EnergyAllocation.value ![3, 2] x - 1) * 2 := by
    by_contra h
    replace h : (EnergyAllocation.value ![3, 2] x - 1) * 2 ≤ 0 := not_lt.1 h
    have : (100 : ℝ) / ((EnergyAllocation.value ![3, 2] x - 1) * 2)
        * ((EnergyAllocation.value ![3, 2] x - 1) * 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ0 h
    rw [hβM] at this
    norm_num at this
  have hMle : (EnergyAllocation.value ![3, 2] x - 1) * 2 ≤ 4 := by linarith
  have hβMle : (100 : ℝ) / ((EnergyAllocation.value ![3, 2] x - 1) * 2)
      * ((EnergyAllocation.value ![3, 2] x - 1) * 2)
      ≤ (EnergyAllocation.value ![3, 2] x - 1) * 2 :=
    mul_le_of_le_one_left hMpos.le hβ1
  rw [hβM] at hβMle
  linarith

#print axioms CapstoneWitness832.witness_unified_constitution
#print axioms CapstoneWitness832.unified_constitution_NEGATIVE

end CapstoneWitness832
