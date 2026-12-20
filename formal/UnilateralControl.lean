/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VotingPower
import GrantKeepsEveryone
import ShareFloor

/-!
# Mechanisms against unilateral control (Stage 1084)

Weights and decisive coalitions as in Stage 1081.

* `no_dictator_of_bound`: if every member's weight is at most `q W`, no member decides alone.
* `cap_blocks`: counting votes as `min (w i) κ` with a cap `κ` no larger than `q` times the
  counted total leaves no member decisive alone, whatever the holdings.
* `cap_dictator_contrast` (NEGATIVE without the cap): a member with more than `q W` decides alone.

**Built on earlier stages.** The equal grant keeps every household's share above a positive floor
(Stage 904, `floor_pos_904`, `not_vanish_904`), and the voted pooling rate keeps a share floor
(Stage 781, `share_floor_781`), so no holder is pushed out. Properness of the quota is
Stage 1081 (`quota_proper_1081`).

**Not claimed here.** That caps cannot be evaded by splitting holdings among nominees.
-/

noncomputable section
open scoped BigOperators

namespace UnilateralControl

open VotingPower

variable {ι : Type*} [Fintype ι]

theorem no_dictator_of_bound {w : ι → ℝ} {q : ℝ} (h : ∀ i, w i ≤ q * weight w Finset.univ)
    (i : ι) : ¬ Decisive w q {i} := by
  rw [single_decisive_iff]; exact not_lt.mpr (h i)

def capped (w : ι → ℝ) (κ : ℝ) : ι → ℝ := fun i => min (w i) κ

theorem cap_blocks {w : ι → ℝ} {q κ : ℝ} (hκ : κ ≤ q * weight (capped w κ) Finset.univ)
    (i : ι) : ¬ Decisive (capped w κ) q {i} :=
  no_dictator_of_bound (fun _ => (min_le_right _ _).trans hκ) i

/-- **NEGATIVE without the cap.** -/
theorem cap_dictator_contrast {w : ι → ℝ} {q : ℝ} {i : ι} (h : q * weight w Finset.univ < w i) :
    Decisive w q {i} := (single_decisive_iff w q i).mpr h

alias quota_proper_1081 := VotingPower.quota_proper
alias floor_pos_904 := GrantKeepsEveryone.floor_pos
alias not_vanish_904 := GrantKeepsEveryone.not_vanish
alias share_floor_781 := ShareFloor.share_floor

/-- Composition (fix-brief alias round): `cap_blocks` composed with Stage 1081's
`quota_proper` (`quota_proper_1081`), applied in the proof at the capped weights: no
singleton is decisive and no two disjoint coalitions are both decisive. -/
theorem cap_quota_composition [DecidableEq ι] {w : ι → ℝ} {q κ : ℝ}
    (hκ : κ ≤ q * weight (capped w κ) Finset.univ) (hw : ∀ i, 0 ≤ capped w κ i)
    (hq : 1 / 2 ≤ q) {S T : Finset ι} (hST : Disjoint S T) (i : ι) :
    ¬ Decisive (capped w κ) q {i} ∧
      ¬ (Decisive (capped w κ) q S ∧ Decisive (capped w κ) q T) :=
  ⟨cap_blocks hκ i, quota_proper_1081 hw hq hST⟩

/-- Witness for `cap_quota_composition`: weights `![10, 1, 1]` capped at `κ = 2` (capped
weights `![2, 1, 1]`, total `4`), quota `q = 1/2`, coalitions `{0}` and `{1}`;
hypotheses checked and the composition applied. -/
theorem cap_quota_composition_witness :
    (2 : ℝ) ≤ (1 / 2) * weight (capped ![10, 1, 1] 2) Finset.univ ∧
      (∀ i, 0 ≤ capped ![10, 1, 1] 2 i) ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      Disjoint ({0} : Finset (Fin 3)) {1} ∧
      ¬ Decisive (capped ![10, 1, 1] 2) (1 / 2) {(0 : Fin 3)} ∧
      ¬ (Decisive (capped ![10, 1, 1] 2) (1 / 2) {0} ∧
        Decisive (capped ![10, 1, 1] 2) (1 / 2) {1}) := by
  have hκ : (2 : ℝ) ≤ (1 / 2) * weight (capped ![10, 1, 1] 2) Finset.univ := by
    norm_num [capped, weight, Fin.sum_univ_three]
  have hw : ∀ i, 0 ≤ capped ![10, 1, 1] 2 i := fun i => by
    fin_cases i <;> norm_num [capped]
  refine ⟨hκ, hw, by norm_num, by decide, ?_⟩
  exact cap_quota_composition (S := ({0} : Finset (Fin 3))) (T := ({1} : Finset (Fin 3)))
    hκ hw (by norm_num) (by decide) 0

/-- NEGATIVE for `cap_quota_composition`: dropping the named hypothesis `hq`
(`1 / 2 ≤ q`) in the same model breaks quota propriety: weights `![2, 2, 2, 2]` capped at
`κ = 2`, quota `q = 1/4`, the disjoint coalitions `{0, 1}` and `{2, 3}` are both
decisive, while `hκ`, `hw` and disjointness still hold. -/
theorem cap_quota_composition_NEGATIVE :
    (2 : ℝ) ≤ (1 / 4) * weight (capped ![2, 2, 2, 2] 2) Finset.univ ∧
      (∀ i, 0 ≤ capped ![2, 2, 2, 2] 2 i) ∧
      Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} ∧
      Decisive (capped ![2, 2, 2, 2] 2) (1 / 4) {0, 1} ∧
      Decisive (capped ![2, 2, 2, 2] 2) (1 / 4) {2, 3} := by
  refine ⟨by norm_num [capped, weight, Fin.sum_univ_four],
    fun i => by fin_cases i <;> norm_num [capped], by decide, ?_, ?_⟩ <;>
    norm_num [Decisive, weight, capped, Fin.sum_univ_four]

end UnilateralControl

#print axioms UnilateralControl.no_dictator_of_bound
#print axioms UnilateralControl.cap_blocks
#print axioms UnilateralControl.cap_dictator_contrast
#print axioms UnilateralControl.cap_quota_composition
#print axioms UnilateralControl.cap_quota_composition_witness
#print axioms UnilateralControl.cap_quota_composition_NEGATIVE
