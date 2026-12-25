/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedShares

/-!

**Status: PROVED.**
# A common shock to saving does not move ownership (Stage 972)

Households save the fractions `θ_t κ_i`: a common factor `θ_t ≠ 0` that may change every period,
times a fixed individual pattern `κ_i`.

* `saveStep_scale`: the saving step depends on the `κ_i` only through their ratios.
* `stepK_scale`: the same for saving followed by issuance.
* `path_scale`: the whole ownership path under `θ_t κ` equals the path under the fixed `κ`.
* `fixed_scale`: a split is stationary under `θ κ` exactly when it is stationary under `κ`.

So booms and slumps that raise or cut everyone's saving rate in the same proportion leave the
ownership path unchanged. Only differences in saving behaviour move shares.

**Not claimed here.** Anything about shocks that hit households in different proportions.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace CommonSavingShock
open VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I]

theorem saveStep_scale (θ : ℝ) (hθ : θ ≠ 0) (κ s : I → ℝ) :
    saveStep (fun i => θ * κ i) s = saveStep κ s := by
  funext i
  unfold saveStep
  have e : ∑ j, θ * κ j * s j = θ * ∑ j, κ j * s j := by
    rw [mul_sum]; exact sum_congr rfl (fun j _ => by ring)
  rw [e, mul_assoc]
  exact mul_div_mul_left _ _ hθ

theorem stepK_scale (γ lam θ : ℝ) (hθ : θ ≠ 0) (κ s : I → ℝ) :
    stepK γ lam (fun i => θ * κ i) s = stepK γ lam κ s := by
  unfold stepK
  rw [saveStep_scale θ hθ]

theorem path_scale (γ lam : ℝ) (θ : ℕ → ℝ) (hθ : ∀ t, θ t ≠ 0) (κ s0 : I → ℝ) :
    pathK γ lam (fun t i => θ t * κ i) s0 = pathK γ lam (fun _ => κ) s0 := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepK γ lam (fun i => θ t * κ i) (pathK γ lam (fun t i => θ t * κ i) s0 t) =
      stepK γ lam κ (pathK γ lam (fun _ => κ) s0 t)
    rw [ih, stepK_scale γ lam (θ t) (hθ t)]

theorem fixed_scale (γ lam θ : ℝ) (hθ : θ ≠ 0) (κ s : I → ℝ) :
    stepK γ lam (fun i => θ * κ i) s = s ↔ stepK γ lam κ s = s := by
  rw [stepK_scale γ lam θ hθ]

/-- Concrete witness. Two households with saving fractions `5 / 8` and
`1 / 4`, issuance growth `γ = 1`, equal-sharing weight `λ = 0` and starting
split `![2 / 3, 1 / 3]`: doubling every saving fraction in every period
leaves the whole ownership path unchanged, by `path_scale`. -/
theorem path_scale_witness :
    pathK 1 0 (fun _t i => (2 : ℝ) * ![5 / 8, 1 / 4] i) ![2 / 3, 1 / 3] =
      pathK 1 0 (fun _ => ![5 / 8, 1 / 4]) ![2 / 3, 1 / 3] :=
  path_scale 1 0 (fun _ => (2 : ℝ)) (fun _ => by norm_num) ![5 / 8, 1 / 4]
    ![2 / 3, 1 / 3]

/-- NEGATIVE. Drop the named hypothesis `hθ` (`θ t ≠ 0` for every `t`). At
the same saving fractions, issuance growth, equal-sharing weight and
starting split, the common factor `θ = 0` does move the path: after one
period household `0` holds `1 / 4` under the zero factor against `2 / 3`
under the fixed pattern, so the `path_scale` conclusion fails. -/
theorem path_scale_NEGATIVE :
    ¬ pathK 1 0 (fun _t i => (0 : ℝ) * ![5 / 8, 1 / 4] i) ![2 / 3, 1 / 3] =
      pathK 1 0 (fun _ => ![5 / 8, 1 / 4]) ![2 / 3, 1 / 3] := by
  intro h
  have h1 := congrFun (congrFun h 1) 0
  norm_num [pathK, stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two] at h1

end CommonSavingShock

#print axioms CommonSavingShock.saveStep_scale
#print axioms CommonSavingShock.stepK_scale
#print axioms CommonSavingShock.path_scale
#print axioms CommonSavingShock.fixed_scale
#print axioms CommonSavingShock.path_scale_witness
#print axioms CommonSavingShock.path_scale_NEGATIVE
