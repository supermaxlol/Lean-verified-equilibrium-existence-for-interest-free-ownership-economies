import UnifiedConstitution
import ConstitutionTransition
import Witness832

/-! Stage 838: a change of regime. The economy runs under old primitives until date `t0` and under new

**Status: PROVED.**
primitives from then on. Does the constitution carry its obligations across the change and reach a new one?

Old regime: claims bound `L0`, capacity `L0`, reserve `T`, an investor holding a foreign share `β0` of the energy
project's revenue. New regime: any primitives satisfying the hypotheses of 832, with claims bound `L1 > L0`.

`regime_change` proves, in one statement:

(i)   The new constitution exists: an optimal energy allocation at the new values, a best evidence test, and a return
      `R ≥ 1` at which the new contributions solve `(R − 1) S(R) = n` with every household's contribution optimal
      (832 applied to the new primitives; its numbers are unique by 833).
(ii)  Claims across the change: keeping the old capacity for `k` dates after `t0` pays every claims path within the
      changing bound at every date exactly when `k (L1 − L0) ≤ T` (835), and at every date the 806 constitution with
      the capacity then in force pays members `I t − C t`.
(iii) The old investor's claim: an ownership share `β0 ∈ [0, 1]` of revenue has no shortfall on any revenue path,
      however the new regime changes revenue; a fixed claim `Q` falls short at exactly the dates when revenue is below
      `Q` (807). The old share still delivers the investor's required receipt in the new regime iff `β0` is at least
      the new least share `Q / M1`; otherwise the investor bears the change, without default or renegotiation.

Not claimed: that the new primitives satisfy 832's hypotheses (they are stated); the best phase-in length; a path of
prices or exchange rates between regimes (both are given in each regime); welfare of the change. -/
noncomputable section
open scoped BigOperators
open Finset Set

namespace RegimeChange
open SustainablePayout ClaimsIncentive ConstitutionEquilibrium ConstitutionTransition

/-- An ownership share never falls short, on any revenue path. -/
theorem own_survives {β0 : ℝ} (hβ1 : β0 ≤ 1) {Rv : ℕ → ℝ} (hRv : ∀ t, 0 ≤ Rv t) (t : ℕ) :
    ShockIncidence.shortfall (β0 * Rv t) (Rv t) = 0 :=
  ShockIncidence.own_shortfall_zero hβ1 (hRv t)

/-- A fixed claim falls short exactly when revenue is below it. -/
theorem fixed_short_iff (Q : ℝ) (Rv : ℕ → ℝ) (t : ℕ) :
    0 < ShockIncidence.shortfall Q (Rv t) ↔ Rv t < Q :=
  ShockIncidence.shortfall_pos_iff Q (Rv t)

/-- The old share meets the required receipt in the new regime iff it is at least the new least share. -/
theorem old_share_meets {β0 Q M1 : ℝ} (hM : 0 < M1) : Q ≤ β0 * M1 ↔ Q / M1 ≤ β0 := by
  rw [div_le_iff₀ hM]

/-- The change of regime. -/
theorem regime_change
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
    {L1 T : ℝ} (hL : 0 < L1) (hLS : L1 < IncomeFixedPoint.S δ wv yo 1) (hT : 0 < T)
    -- the old regime and the switch
    {L0 : ℝ} (hL00 : 0 < L0) (hL01 : L0 < L1) (t0 kk : ℕ)
    {I : ℕ → ℝ} (hI : ∀ t, Cp t0 kk L0 L1 t < I t)
    {β0 : ℝ} (hβ1 : β0 ≤ 1) {Rv : ℕ → ℝ} (hRv : ∀ t, 0 ≤ Rv t) :
    -- (i) the new constitution
    (∃ x, EnergyAllocation.feasible cp Eg x ∧
      (∀ x', EnergyAllocation.feasible cp Eg x' → EnergyAllocation.value v x' ≤ EnergyAllocation.value v x) ∧
      ∃ σs ∈ GeneralEvidence.feas al B k, ∃ R, 1 ≤ R ∧
        (R - 1) * IncomeFixedPoint.S δ wv yo R
          = GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be σs
            + (1 - Q / ((EnergyAllocation.value v x - δb) * K0)) * ((EnergyAllocation.value v x - δb) * K0) ∧
        (∀ h, ∀ τ, 0 ≤ τ → τ < wv h →
          IncomeFixedPoint.U (δ h) (wv h) (yo h) R τ
            ≤ IncomeFixedPoint.U (δ h) (wv h) (yo h) R (IncomeFixedPoint.ts (δ h) (wv h) (yo h) R)) ∧
        (Q ≤ β0 * ((EnergyAllocation.value v x - δb) * K0) ↔
          Q / ((EnergyAllocation.value v x - δb) * K0) ≤ β0)) ∧
    -- (ii) claims across the change
    (coversTV (Lb t0 L0 L1) (Cp t0 kk L0 L1) T ↔ kk * (L1 - L0) ≤ T) ∧
    (∀ t : ℕ, capc (I t) (rh (I t) (Cp t0 kk L0 L1 t) T) (kh (Cp t0 kk L0 L1 t) T) = Cp t0 kk L0 L1 t ∧
      pay (kh (Cp t0 kk L0 L1 t) T) (I t) (rh (I t) (Cp t0 kk L0 L1 t) T) = I t - Cp t0 kk L0 L1 t) ∧
    -- (iii) the old investor's claim
    (∀ t : ℕ, ShockIncidence.shortfall (β0 * Rv t) (Rv t) = 0) ∧
    (∀ t : ℕ, 0 < ShockIncidence.shortfall Q (Rv t) ↔ Rv t < Q) := by
  have hC : ∀ t, 0 < Cp t0 kk L0 L1 t := fun t => by
    unfold Cp; split_ifs <;> linarith
  refine ⟨?_, phase_in t0 kk hL00.le hL01, constitution_tv hT hC hI, own_survives hβ1 hRv,
    fixed_short_iff Q Rv⟩
  have U := UnifiedConstitution.unified_constitution hδ hδ1 hw hy hal hbe h1 hg hAc hs0 hsf hS1 hcap hn1
    hcp hEg hz hδb0 hzδ hK0 hδt hQ0 hQz hL hLS hT
  obtain ⟨x, hx, hopt, -, σs, hσs, R, hR, -, -, hRS, hho, -⟩ := U
  refine ⟨x, hx, hopt, σs, hσs, R, hR, hRS, hho, ?_⟩
  have hyz : EnergyAllocation.value v z ≤ EnergyAllocation.value v x := hopt z hz
  exact old_share_meets (mul_pos (by linarith) hK0)
/-- Joint satisfiability witness for `regime_change`.
The new regime uses the concrete primitives of the stage 832 witness.
The old claims bound is `1 / 2`.
The new claims bound is `1`.
The switch date is `1` and the phase-in length is `1`.
Income is `2` at every date.
The old ownership share is `1 / 2`.
Revenue is `1` at every date.
Every hypothesis is discharged at these concrete primitives.
The headline is then applied by name. -/
theorem regime_change_witness :
    (∃ x, EnergyAllocation.feasible ![1, 1] 1 x ∧
      (∀ x', EnergyAllocation.feasible ![1, 1] 1 x' →
        EnergyAllocation.value ![3, 2] x' ≤ EnergyAllocation.value ![3, 2] x) ∧
      ∃ σs ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1, ∃ R, 1 ≤ R ∧
        (R - 1) * IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R
          = GeneralEvidence.flg (1 / 2) (TrancheFromProduction.D 1 2 1) 1
              (fun σ => σ / 4) (fun σ => σ / 2) σs
            + (1 - 2 / ((EnergyAllocation.value ![3, 2] x - 1) * 2))
              * ((EnergyAllocation.value ![3, 2] x - 1) * 2) ∧
        (∀ h, ∀ τ, 0 ≤ τ → τ < ![4, 4] h →
          IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R τ
            ≤ IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R
              (IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R)) ∧
        (2 ≤ (1 / 2) * ((EnergyAllocation.value ![3, 2] x - 1) * 2) ↔
          2 / ((EnergyAllocation.value ![3, 2] x - 1) * 2) ≤ 1 / 2)) ∧
    (coversTV (Lb 1 (1 / 2) 1) (Cp 1 1 (1 / 2) 1) 1 ↔
      ((1 : ℕ) : ℝ) * (1 - 1 / 2) ≤ 1) ∧
    (∀ t : ℕ, capc ((fun _ => (2 : ℝ)) t) (rh ((fun _ => (2 : ℝ)) t) (Cp 1 1 (1 / 2) 1 t) 1)
        (kh (Cp 1 1 (1 / 2) 1 t) 1) = Cp 1 1 (1 / 2) 1 t ∧
      pay (kh (Cp 1 1 (1 / 2) 1 t) 1) ((fun _ => (2 : ℝ)) t)
        (rh ((fun _ => (2 : ℝ)) t) (Cp 1 1 (1 / 2) 1 t) 1)
        = (fun _ => (2 : ℝ)) t - Cp 1 1 (1 / 2) 1 t) ∧
    (∀ t : ℕ, ShockIncidence.shortfall ((1 / 2) * (fun _ => (1 : ℝ)) t)
      ((fun _ => (1 : ℝ)) t) = 0) ∧
    (∀ t : ℕ, 0 < ShockIncidence.shortfall 2 ((fun _ => (1 : ℝ)) t) ↔
      (fun _ => (1 : ℝ)) t < 2) := by
  have hS : (1 : ℝ) < IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] 1 := by
    rw [CapstoneWitness832.S_one]; norm_num
  exact regime_change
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
    (by rw [CapstoneWitness832.dmin_wit]; norm_num)
    (by linarith)
    (by
      simp only [TrancheFromProduction.val, TrancheFromProduction.D,
        TrancheFromProduction.pistar]
      rw [CapstoneWitness832.S_one]; norm_num)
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
    (L1 := 1) (T := 1) (by norm_num) hS (by norm_num)
    (L0 := 1 / 2) (by norm_num) (by norm_num) 1 1
    (I := fun _ => 2)
    (by
      intro t
      unfold Cp
      split_ifs <;> norm_num)
    (β0 := 1 / 2) (by norm_num)
    (Rv := fun _ => 1) (by intro t; norm_num)

/-- NEGATIVE for `regime_change`.
The same primitives are kept, except the required receipt is `Q = 100`.
This drops the named hypothesis `hQz`.
The optimal energy value is `3`.
The guaranteed payout base is then `4`.
The return equation would need a negative left side.
Its left side is non-negative.
So the full headline conclusion is false. -/
theorem regime_change_NEGATIVE :
    ¬ ((∃ x, EnergyAllocation.feasible ![1, 1] 1 x ∧
      (∀ x', EnergyAllocation.feasible ![1, 1] 1 x' →
        EnergyAllocation.value ![3, 2] x' ≤ EnergyAllocation.value ![3, 2] x) ∧
      ∃ σs ∈ GeneralEvidence.feas (fun σ => σ / 4) 1 1, ∃ R, 1 ≤ R ∧
        (R - 1) * IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R
          = GeneralEvidence.flg (1 / 2) (TrancheFromProduction.D 1 2 1) 1
              (fun σ => σ / 4) (fun σ => σ / 2) σs
            + (1 - 100 / ((EnergyAllocation.value ![3, 2] x - 1) * 2))
              * ((EnergyAllocation.value ![3, 2] x - 1) * 2) ∧
        (∀ h, ∀ τ, 0 ≤ τ → τ < ![4, 4] h →
          IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R τ
            ≤ IncomeFixedPoint.U (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R
              (IncomeFixedPoint.ts (![1 / 2, 3 / 4] h) (![4, 4] h) (![1 / 4, 1 / 4] h) R)) ∧
        (100 ≤ (1 / 2) * ((EnergyAllocation.value ![3, 2] x - 1) * 2) ↔
          100 / ((EnergyAllocation.value ![3, 2] x - 1) * 2) ≤ 1 / 2)) ∧
    (coversTV (Lb 1 (1 / 2) 1) (Cp 1 1 (1 / 2) 1) 1 ↔
      ((1 : ℕ) : ℝ) * (1 - 1 / 2) ≤ 1) ∧
    (∀ t : ℕ, capc ((fun _ => (2 : ℝ)) t) (rh ((fun _ => (2 : ℝ)) t) (Cp 1 1 (1 / 2) 1 t) 1)
        (kh (Cp 1 1 (1 / 2) 1 t) 1) = Cp 1 1 (1 / 2) 1 t ∧
      pay (kh (Cp 1 1 (1 / 2) 1 t) 1) ((fun _ => (2 : ℝ)) t)
        (rh ((fun _ => (2 : ℝ)) t) (Cp 1 1 (1 / 2) 1 t) 1)
        = (fun _ => (2 : ℝ)) t - Cp 1 1 (1 / 2) 1 t) ∧
    (∀ t : ℕ, ShockIncidence.shortfall ((1 / 2) * (fun _ => (1 : ℝ)) t)
      ((fun _ => (1 : ℝ)) t) = 0) ∧
    (∀ t : ℕ, 0 < ShockIncidence.shortfall 100 ((fun _ => (1 : ℝ)) t) ↔
      (fun _ => (1 : ℝ)) t < 100)) := by
  rintro ⟨⟨x, hx, hopt, σs, hσs, R, hR, heq, _hopt_h, _hmeets⟩,
    _hphase, _hconst, _hown, _hfixed⟩
  obtain ⟨hxnn, hxsum⟩ := hx
  have hx0 := (hxnn 0).1
  have hx1 := (hxnn 1).1
  rw [Fin.sum_univ_two] at hxsum
  have hy_le : EnergyAllocation.value ![3, 2] x ≤ 3 := by
    simp only [EnergyAllocation.value, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  have hz_feas : EnergyAllocation.feasible ![1, 1] 1 ![1, 0] := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have hy_ge : (3 : ℝ) ≤ EnergyAllocation.value ![3, 2] x := by
    have h := hopt ![1, 0] hz_feas
    have hz_val : EnergyAllocation.value ![3, 2] ![1, 0] = 3 := by
      norm_num [EnergyAllocation.value, Fin.sum_univ_two]
    rw [hz_val] at h
    exact h
  have hy : EnergyAllocation.value ![3, 2] x = 3 := le_antisymm hy_le hy_ge
  have hσ0 : (0 : ℝ) ≤ σs := hσs.1.1
  have hflg : GeneralEvidence.flg (1 / 2) (TrancheFromProduction.D 1 2 1) 1
      (fun σ => σ / 4) (fun σ => σ / 2) σs ≤ 1 / 4 := by
    simp only [GeneralEvidence.flg, TrancheFromProduction.D,
      TrancheFromProduction.pistar]
    norm_num
    linarith
  have hSnn : 0 ≤ IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R := by
    unfold IncomeFixedPoint.S
    apply Finset.sum_nonneg
    intro h _
    have hδ : (0 : ℝ) < ![1 / 2, 3 / 4] h := by fin_cases h <;> norm_num
    have hw : (0 : ℝ) < ![4, 4] h := by fin_cases h <;> norm_num
    have hyh : (0 : ℝ) < ![1 / 4, 1 / 4] h := by fin_cases h <;> norm_num
    exact (IncomeFixedPoint.ts_mem hδ hw (lt_of_lt_of_le one_pos hR) hyh).1
  have hlhs : 0 ≤ (R - 1)
      * IncomeFixedPoint.S ![1 / 2, 3 / 4] ![4, 4] ![1 / 4, 1 / 4] R :=
    mul_nonneg (by linarith) hSnn
  rw [hy] at heq
  norm_num at heq
  linarith

#print axioms RegimeChange.own_survives
#print axioms RegimeChange.fixed_short_iff
#print axioms RegimeChange.old_share_meets
#print axioms RegimeChange.regime_change
#print axioms RegimeChange.regime_change_witness
#print axioms RegimeChange.regime_change_NEGATIVE

end RegimeChange
