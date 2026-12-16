/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import HawkinsSimon

/-!
# InputOutputRequirementMatrix (Stage 1528)

TEER roadmap 1517--1616, Stage 1528: `InputOutputRequirementMatrix`. Integrated stage, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `HawkinsSimon.productive_iff_solution` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `HawkinsSimon.productive_iff_solution`)
* `hprod_drop_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.
-/

namespace InputOutputRequirementMatrix

noncomputable section

theorem headline {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA0 : ∀ i j, 0 ≤ A i j)
    (hprod : HawkinsSimon.Productive A) :
    ∃ c x : n → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧ x - A.mulVec x = c := by
  obtain ⟨c, x, hc, hx, hEq⟩ :=
    (HawkinsSimon.productive_iff_solution hA0).mp hprod
  exact ⟨c, x, hc, hx, by nth_rewrite 1 [hEq]; abel⟩

/-- NEGATIVE: same one-sector model with non-negative requirements,
with `hprod` dropped. The requirement matrix is the identity, it
is not productive, and no positive net output exists. -/
theorem hprod_drop_NEGATIVE :
    (∀ i j, 0 ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j) ∧
      ¬ HawkinsSimon.Productive (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ ∃ c x : Fin 1 → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧
        x - (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x = c := by
  refine ⟨fun i j => by
    fin_cases i
    fin_cases j
    simp, ?_, ?_⟩
  · rintro ⟨-, r, -, hAr⟩
    have h := hAr 0
    simp [Matrix.one_mulVec] at h
  · rintro ⟨c, x, hc, -, hEq⟩
    have h := congrFun hEq 0
    have hc0 := hc 0
    simp [Matrix.one_mulVec] at h
    linarith

theorem witness_concrete :
    ∃ c x : Fin 1 → ℝ, (∀ i, 0 < c i) ∧ (∀ i, 0 ≤ x i) ∧
      x - (0 : Matrix (Fin 1) (Fin 1) ℝ).mulVec x = c := by
  have hA0 : ∀ i j, 0 ≤ (0 : Matrix (Fin 1) (Fin 1) ℝ) i j :=
    fun i j => by simp
  have hprod : HawkinsSimon.Productive (0 : Matrix (Fin 1) (Fin 1) ℝ) :=
    ⟨hA0, fun _ => 1, fun _ => by norm_num, fun i => by simp⟩
  exact headline (A := (0 : Matrix (Fin 1) (Fin 1) ℝ)) hA0 hprod

#print axioms InputOutputRequirementMatrix.headline
#print axioms InputOutputRequirementMatrix.hprod_drop_NEGATIVE
#print axioms InputOutputRequirementMatrix.witness_concrete

end

end InputOutputRequirementMatrix
