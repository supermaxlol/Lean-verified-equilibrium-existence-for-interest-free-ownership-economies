/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import UnifiedConstitution

/-!
# InstitutionalReproductionProposition (Stage 1586)

TEER roadmap 1517--1616, Stage 1586: `InstitutionalReproductionProposition`. Separate draft mirror, not integrated into the formal library. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `UnifiedConstitution.unified_constitution` (imported from `UnifiedConstitution`): it extracts the energy-allocation optimum leg of the unified constitution theorem; most supplied hypotheses serve the unextracted legs. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: all twenty-six hypotheses discharged at stated numbers; optimal allocation value at least `3`.

**NEGATIVE.** `energy_budget_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: energy budget `-1` has no feasible allocation.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `energy_budget_dropped_NEGATIVE` above. Composition: the `headline` proof applies `UnifiedConstitution.unified_constitution`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `headline`, `energy_budget_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `ReproductionMargins`, `weakestReproductionMargin`, `weakest_le_capacity`, `weakest_le_budget`, `weakest_pos_of_all_pos`; replaced `zero_budget_margin_NEGATIVE` with `energy_budget_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `UnifiedConstitution.unified_constitution` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `UnifiedConstitution`: `UnifiedConstitution.unified_constitution`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** extracting and joining the remaining unified-constitution legs; the headline is an energy optimum, not a general institutional reproduction theorem.

**Not claimed.** No new proof of `UnifiedConstitution.unified_constitution`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace InstitutionalReproductionProposition

/-- Headline bridge/interface corollary: applies
`UnifiedConstitution.unified_constitution` to the same objects. -/
theorem headline {H : Type*} [inst : Fintype H] [inst_1 : Nonempty H] {δ wv yo : H → ℝ} {al be : ℝ → ℝ} {πp wf B k : ℝ} {g A c δs : ℝ} {ι : Type*} [inst_2 : Fintype ι] {cp v : ι → ℝ} {Eg : ℝ} {z : ι → ℝ} {δb K0 Q : ℝ} {δt : ℕ → ℝ} {Lmax T : ℝ} (h1 : (∀ (h : H), 0 < δ h)) (h2 : (∀ (h : H), δ h < 1)) (h3 : (∀ (h : H), 0 < wv h)) (h4 : (∀ (h : H), 0 < yo h)) (h5 : Continuous al) (h6 : Continuous be) (h7 : al 1 * (B + k) ≤ k) (h8 : 0 < g) (h9 : c < A) (h10 : 0 ≤ δs) (h11 : δs < UnanimousTranche.dmin δ) (h12 : 0 < IncomeFixedPoint.S δ wv yo 1) (h13 : TrancheFromProduction.val δs (TrancheFromProduction.D g A c) ≤ IncomeFixedPoint.S δ wv yo 1) (h14 : 0 ≤ GeneralEvidence.flg πp (TrancheFromProduction.D g A c) wf al be 1) (h15 : (∀ (i : ι), 0 ≤ cp i)) (h16 : 0 ≤ Eg) (h17 : EnergyAllocation.feasible cp Eg z) (h18 : 0 ≤ δb) (h19 : δb < EnergyAllocation.value v z) (h20 : 0 < K0) (h21 : (∀ (t : ℕ), δt t ≤ δb)) (h22 : 0 ≤ Q) (h23 : Q ≤ (EnergyAllocation.value v z - δb) * K0) (h24 : 0 < Lmax) (h25 : Lmax < IncomeFixedPoint.S δ wv yo 1) (h26 : 0 < T) :
    ∃ x, EnergyAllocation.feasible cp Eg x ∧ ∀ (x' : ι → ℝ), EnergyAllocation.feasible cp Eg x' → EnergyAllocation.value v x' ≤ EnergyAllocation.value v x := by
  obtain ⟨x, hfeas, hopt, _rest⟩ := @UnifiedConstitution.unified_constitution H inst inst_1 δ wv yo h1 h2 h3 h4 al be h5 h6 πp wf B k h7 g A c δs h8 h9 h10 h11 h12 h13 h14 ι inst_2 cp v Eg h15 h16 z h17 δb K0 Q δt h18 h19 h20 h21 h22 h23 Lmax T h24 h25 h26
  exact ⟨x, hfeas, hopt⟩
/-- NEGATIVE (hypothesis drop): one energy use with capacity `2`
and value `3`, but energy budget `-1`, breaks the non-negative
budget hypothesis. No feasible allocation exists, since a
non-negative allocation cannot sum to at most `-1`, so the
headline optimum conclusion fails. Capacity non-negativity still
holds. -/
theorem energy_budget_dropped_NEGATIVE :
    (¬ (0 : ℝ) ≤ -1) ∧
      (∀ i : Fin 1, 0 ≤ (fun _ : Fin 1 => (2 : ℝ)) i) ∧
      ¬ ∃ x : Fin 1 → ℝ,
          EnergyAllocation.feasible (fun _ : Fin 1 => (2 : ℝ)) (-1) x ∧
            ∀ x' : Fin 1 → ℝ,
              EnergyAllocation.feasible (fun _ : Fin 1 => (2 : ℝ)) (-1) x'
                → EnergyAllocation.value (fun _ : Fin 1 => (3 : ℝ)) x'
                  ≤ EnergyAllocation.value (fun _ : Fin 1 => (3 : ℝ)) x := by
  refine ⟨by norm_num, fun _ => by norm_num, ?_⟩
  rintro ⟨x, hfeas, -⟩
  have hx0 : 0 ≤ x 0 := (hfeas.1 0).1
  have hsum := hfeas.2
  simp at hsum
  linarith

/-- Non-vacuity witness: one household type with patience `1 / 2`,
weight `4`, other income `1`, so contributions at return `1` are
`2 / 3`; zero evidence functions; production dividend `1 / 4`;
one energy use with capacity `2`, value `3`, budget `1` and
feasible allocation `1` of value `3`; depreciation bound `1`,
starting capacity `1`, required receipt `1`, claims bound `1 / 2`,
reserve `1`. Every headline hypothesis is discharged at these
numbers and `headline` gives a feasible optimal allocation of
value at least `3`. -/
theorem witness_concrete :
    ∃ x : Fin 1 → ℝ,
      EnergyAllocation.feasible (fun _ : Fin 1 => (2 : ℝ)) 1 x ∧
        (∀ x' : Fin 1 → ℝ,
          EnergyAllocation.feasible (fun _ : Fin 1 => (2 : ℝ)) 1 x'
            → EnergyAllocation.value (fun _ : Fin 1 => (3 : ℝ)) x'
              ≤ EnergyAllocation.value (fun _ : Fin 1 => (3 : ℝ)) x) ∧
        3 ≤ EnergyAllocation.value (fun _ : Fin 1 => (3 : ℝ)) x := by
  have hz : EnergyAllocation.feasible (fun _ : Fin 1 => (2 : ℝ)) 1
      (fun _ : Fin 1 => (1 : ℝ)) :=
    ⟨fun _ => ⟨by norm_num, by norm_num⟩, by simp⟩
  obtain ⟨x, hfeas, hopt⟩ := headline (H := Fin 1)
    (δ := fun _ : Fin 1 => (1 : ℝ) / 2) (wv := fun _ : Fin 1 => (4 : ℝ))
    (yo := fun _ : Fin 1 => (1 : ℝ)) (al := fun _ : ℝ => (0 : ℝ))
    (be := fun _ : ℝ => (0 : ℝ)) (πp := 0) (wf := 0) (B := 0) (k := 1)
    (g := 1 / 8) (A := 2) (c := 0) (δs := 0) (ι := Fin 1)
    (cp := fun _ : Fin 1 => (2 : ℝ)) (v := fun _ : Fin 1 => (3 : ℝ))
    (Eg := 1) (z := fun _ : Fin 1 => (1 : ℝ)) (δb := 1) (K0 := 1)
    (Q := 1) (δt := fun _ : ℕ => (0 : ℝ)) (Lmax := 1 / 2) (T := 1)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    continuous_const continuous_const (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [UnanimousTranche.dmin])
    (by norm_num [IncomeFixedPoint.S, IncomeFixedPoint.ts])
    (by norm_num [TrancheFromProduction.val, TrancheFromProduction.D,
      TrancheFromProduction.pistar, IncomeFixedPoint.S,
      IncomeFixedPoint.ts])
    (by norm_num [GeneralEvidence.flg])
    (fun _ => by norm_num) (by norm_num) hz
    (by norm_num)
    (by norm_num [EnergyAllocation.value])
    (by norm_num) (fun _ => by norm_num) (by norm_num)
    (by norm_num [EnergyAllocation.value])
    (by norm_num)
    (by norm_num [IncomeFixedPoint.S, IncomeFixedPoint.ts])
    (by norm_num)
  refine ⟨x, hfeas, hopt, ?_⟩
  have hge := hopt (fun _ : Fin 1 => (1 : ℝ)) hz
  norm_num [EnergyAllocation.value] at hge ⊢
  exact hge

end InstitutionalReproductionProposition

#print axioms InstitutionalReproductionProposition.headline
#print axioms InstitutionalReproductionProposition.energy_budget_dropped_NEGATIVE
#print axioms InstitutionalReproductionProposition.witness_concrete
