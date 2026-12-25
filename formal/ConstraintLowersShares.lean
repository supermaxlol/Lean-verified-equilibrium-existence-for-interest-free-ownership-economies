/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryUniqueN
import ConstrainedShares

/-!

**Status: PROVED.**
# The no-borrowing limit lowers impatient households' shares to the floor (Stage 918)

Stage 911 found the resting shares when every household saves a fraction of wealth (the
unconstrained step). Stage 909 found that under the no-borrowing limit, with one saver, every
other household holds exactly the issuance floor `(1 - λ) γ / n / (1 + γ)`.

* `unconstrained_above_floor`: in the unconstrained resting distribution every share is
  strictly above the floor.
* `constraint_lowers_shares`: so for each non-saver, the constrained share (the floor) is
  strictly below its unconstrained resting share.

The borrowing limit matters for the result. Without it, impatient households keep a share above
the floor; with it, they keep only what issuance gives them.

**Not claimed here.** The size of the gap in closed form, and the many-saver constrained case.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace ConstraintLowersShares
open VotedOwnership GrantSaving StationaryUniqueN ConstrainedShares

variable {I : Type*} [Fintype I]

/-- **Unconstrained resting shares sit strictly above the floor.** -/
theorem unconstrained_above_floor [Nonempty I] (γ lam : ℝ) (β s : I → ℝ) (hγ : 0 < γ)
    (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) (i : I) :
    (1 - lam) * γ / (Fintype.card I : ℝ) / (1 + γ) < s i := by
  have hB := weight_pos β s hβ hs
  have h1γ : (0 : ℝ) < 1 + γ := by linarith
  have hsi := fixed_pos γ lam β s hγ hl0 hl1 hβ hs hfix i
  have ha : 0 < 1 + lam * γ := by nlinarith [mul_nonneg hl0 hγ.le]
  have e := fixed_eq γ lam β s hγ.le hβ hs hfix i
  have e2 : s i * (1 + γ) * (∑ j, β j * s j) =
      (1 - lam) * γ / (Fintype.card I : ℝ) * (∑ j, β j * s j) +
        s i * (1 + lam * γ) * β i := by linear_combination e
  have hpos : 0 < s i * (1 + lam * γ) * β i := mul_pos (mul_pos hsi ha) (hβ i)
  rw [div_lt_iff₀ h1γ]
  by_contra hc
  have hc := not_lt.1 hc
  have := mul_le_mul_of_nonneg_right hc hB.le
  linarith

/-- **The borrowing limit pushes each non-saver down to the floor.** -/
theorem constraint_lowers_shares [Nonempty I] [DecidableEq I] (γ lam : ℝ) (β s : I → ℝ)
    (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1) (hβ : ∀ j, 0 < β j) (hs : Simplex s)
    (hfix : jointStep γ lam β s = s) (i0 i : I) (hi : i ≠ i0) :
    issue γ lam (fun k => if k = i0 then (1 : ℝ) else 0) i < s i := by
  rw [other_share γ lam i0 i hi]
  exact unconstrained_above_floor γ lam β s hγ hl0 hl1 hβ hs hfix i

/-- Concrete witness for `constraint_lowers_shares`, applied by name at
two households (`Fin 2`), `γ = 1`, `λ = 0`, equal patience
`fun _ => 1 / 2`, resting shares `![1 / 2, 1 / 2]`, saver `i0 = 0` and
non-saver `i = 1`: the constrained share of household `1` (the floor
`1 / 4`) is strictly below its unconstrained resting share `1 / 2`. -/
theorem constraint_lowers_shares_witness :
    issue 1 0 (fun k : Fin 2 => if k = 0 then (1 : ℝ) else 0) 1 <
      (![1 / 2, 1 / 2] : Fin 2 → ℝ) 1 := by
  have hs : Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hfix : jointStep 1 0 (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2] =
      ![1 / 2, 1 / 2] := by
    funext i
    fin_cases i <;> norm_num [jointStep, patienceStep, VotedOwnership.issue,
      Fin.sum_univ_two, Fintype.card_fin]
  exact constraint_lowers_shares (I := Fin 2) 1 0 (fun _ : Fin 2 => (1 / 2 : ℝ))
    ![1 / 2, 1 / 2] (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num) hs hfix 0 1 (by norm_num)

/-- NEGATIVE for `constraint_lowers_shares`, dropping the single named
hypothesis `hl0` (`0 ≤ lam`) in the same model with `λ = -1` in place
of `λ = 0`; `hγ`, `hl1`, `hβ`, `hs`, `hfix` and `hi` still hold, since
at equal patience and equal shares the joint step still rests at
`![1 / 2, 1 / 2]`. But the floor rises to
`(1 - (-1)) * 1 / 2 / (1 + 1) = 1 / 2`, exactly the resting share, so
the strict lowering fails. Stated over every index type and every
parameter with all other hypotheses kept. -/
theorem constraint_lowers_shares_NEGATIVE :
    ¬ ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (γ lam : ℝ) (β s : I → ℝ),
      0 < γ → lam < 1 → (∀ j, 0 < β j) → Simplex s →
      jointStep γ lam β s = s → ∀ (i0 i : I), i ≠ i0 →
      issue γ lam (fun k => if k = i0 then (1 : ℝ) else 0) i < s i := by
  intro h
  have hs : Simplex (![1 / 2, 1 / 2] : Fin 2 → ℝ) :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hfix : jointStep 1 (-1) (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2] =
      ![1 / 2, 1 / 2] := by
    funext i
    fin_cases i <;> norm_num [jointStep, patienceStep, VotedOwnership.issue,
      Fin.sum_univ_two, Fintype.card_fin]
  have h1 := h (Fin 2) 1 (-1) (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 2, 1 / 2]
    (by norm_num) (by norm_num) (fun _ => by norm_num) hs hfix 0 1 (by decide)
  norm_num [VotedOwnership.issue, Fintype.card_fin] at h1

end ConstraintLowersShares

#print axioms ConstraintLowersShares.unconstrained_above_floor
#print axioms ConstraintLowersShares.constraint_lowers_shares
#print axioms ConstraintLowersShares.constraint_lowers_shares_witness
#print axioms ConstraintLowersShares.constraint_lowers_shares_NEGATIVE
