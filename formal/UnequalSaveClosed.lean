/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedShares

/-!
# Unequal saving fractions under pro-rata issuance: closed form (Stage 955)

**Status: PROVED.**

Stages 939 to 942 assumed tied savers save the same fraction. Here each household saves its own
fixed fraction `κ i > 0`, and issuance is purely pro rata (`λ = 1`).

* `pos_mass`: if some starting share is positive, `∑ κ_j^t s_{0,j} > 0` at every date.
* `closed_form`: `s_{t,i} = κ_i^t s_{0,i} / ∑_j κ_j^t s_{0,j}` at every date.
* `ratio`: `s_{t,i} κ_j^t s_{0,j} = s_{t,j} κ_i^t s_{0,i}`. Relative shares move by the factor
  `κ_i / κ_j` each date.

**Not claimed here.** Issuance with an equal part (`λ < 1`) and unequal fractions. That is open.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace UnequalSaveClosed
open VotedOwnership ConstrainedShares

variable {I : Type*} [Fintype I]

theorem pos_mass (κ s0 : I → ℝ) (hκ : ∀ i, 0 < κ i) (hs0 : Simplex s0) (i0 : I)
    (hi0 : 0 < s0 i0) (t : ℕ) : 0 < ∑ j, κ j ^ t * s0 j :=
  sum_pos' (fun j _ => mul_nonneg (pow_nonneg (hκ j).le _) (hs0.1 j))
    ⟨i0, mem_univ _, mul_pos (pow_pos (hκ i0) _) hi0⟩

theorem closed_form (γ : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i)
    (hs0 : Simplex s0) (i0 : I) (hi0 : 0 < s0 i0) (t : ℕ) :
    pathK γ 1 (fun _ => κ) s0 t = fun i => κ i ^ t * s0 i / ∑ j, κ j ^ t * s0 j := by
  induction t with
  | zero =>
    funext i
    simp [pathK, hs0.2]
  | succ t ih =>
    rw [pathK_succ, issue_one γ _ hγ, ih]
    funext i
    have hD := pos_mass κ s0 hκ hs0 i0 hi0 t
    have hD1 := pos_mass κ s0 hκ hs0 i0 hi0 (t + 1)
    have hS : ∑ j, κ j * (κ j ^ t * s0 j / ∑ k, κ k ^ t * s0 k) =
        (∑ j, κ j ^ (t + 1) * s0 j) / ∑ k, κ k ^ t * s0 k := by
      rw [sum_div]
      exact sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
    simp only [saveStep]
    rw [hS]
    field_simp
    ring

theorem ratio (γ : ℝ) (κ s0 : I → ℝ) (hγ : 0 ≤ γ) (hκ : ∀ i, 0 < κ i) (hs0 : Simplex s0)
    (i0 : I) (hi0 : 0 < s0 i0) (t : ℕ) (i j : I) :
    pathK γ 1 (fun _ => κ) s0 t i * (κ j ^ t * s0 j) =
      pathK γ 1 (fun _ => κ) s0 t j * (κ i ^ t * s0 i) := by
  rw [closed_form γ κ s0 hγ hκ hs0 i0 hi0 t]
  ring


/-- Backfill witness (Stage 955): `closed_form` at `γ = 0`, saving
fractions `κ = ![1 / 2, 1 / 4]`, starting shares `s0 = ![1 / 2, 1 / 2]`,
positive holder `i0 = 0`, at date `t = 1`. -/
theorem witness_closed_form :
    pathK 0 1 (fun _ : ℕ => ![(1 / 2 : ℝ), 1 / 4]) ![(1 / 2 : ℝ), 1 / 2] 1 =
      fun i : Fin 2 => ![(1 / 2 : ℝ), 1 / 4] i ^ 1 * ![(1 / 2 : ℝ), 1 / 2] i /
        ∑ j, ![(1 / 2 : ℝ), 1 / 4] j ^ 1 * ![(1 / 2 : ℝ), 1 / 2] j := by
  refine closed_form 0 _ _ (by norm_num) ?_ ?_ 0 (by norm_num) 1
  · intro i
    fin_cases i
    · norm_num
    · norm_num
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · norm_num
      · norm_num
    · norm_num [Fin.sum_univ_two]

/-- Backfill NEGATIVE (Stage 955): dropping the named hypothesis `hκ`
(`∀ i, 0 < κ i`) in the same model breaks `pos_mass`: with
`κ = ![-1 / 2, 1 / 4]` and the same starting shares, the mass at
`t = 1` is `-1 / 8`, not positive. The simplex and positive-holder
hypotheses still hold. -/
theorem pos_mass_NEGATIVE :
    ¬ ∀ κ s0 : Fin 2 → ℝ, Simplex s0 → ∀ i0, 0 < s0 i0 → ∀ t : ℕ,
      0 < ∑ j, κ j ^ t * s0 j := by
  intro h
  have h1 := h ![(-1 / 2 : ℝ), 1 / 4] ![(1 / 2 : ℝ), 1 / 2]
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩ 0
    (by norm_num) 1
  norm_num [Fin.sum_univ_two] at h1

end UnequalSaveClosed

#print axioms UnequalSaveClosed.pos_mass
#print axioms UnequalSaveClosed.closed_form
#print axioms UnequalSaveClosed.ratio
#print axioms UnequalSaveClosed.witness_closed_form
#print axioms UnequalSaveClosed.pos_mass_NEGATIVE
