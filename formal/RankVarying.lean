/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import VaryingJoint
import RankStrict

/-!
# Rank order under a changing issuance rule (Stage 906)

**Status: PROVED.**

Stages 897 and 901 proved rank order is kept when `λ` is fixed. Here `λ_t` may change every date,
for example by vote.

* `jointPathV_rank`: a household at least as patient and at least as rich stays at least as rich.
* `jointPathV_strict`: if it starts strictly richer, it stays strictly richer.
* `jointPathV_tie`: equal patience and equal start stay equal.

No choice of rules over time can reorder households of equal-or-greater patience.

**Not claimed.** Anything when the richer household is less patient.
-/

noncomputable section

namespace RankVarying

open VotedOwnership GrantSaving VaryingJoint

variable {I : Type*} [Fintype I]

theorem jointPathV_rank [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0)
    {i j : I} (hb : β i ≤ β j) (h0 : s0 i ≤ s0 j) (t : ℕ) :
    jointPathV γ lam β s0 t i ≤ jointPathV γ lam β s0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact RankPreservation.jointStep_mono γ (lam t) β _ hγ (hl0 t) hβ
      (jointPathV_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t) hb ih

theorem jointPathV_strict [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0)
    {i j : I} (hb : β i ≤ β j) (h0 : s0 i < s0 j) (t : ℕ) :
    jointPathV γ lam β s0 t i < jointPathV γ lam β s0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact RankStrict.issue_strictMono γ (lam t) _ hγ (hl0 t)
      (RankStrict.patience_strict β _ hβ (jointPathV_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t)
        hb ih)

theorem jointPathV_tie [Nonempty I] (γ : ℝ) (lam : ℕ → ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ)
    (hl0 : ∀ k, 0 ≤ lam k) (hl1 : ∀ k, lam k ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0)
    {i j : I} (hb : β i = β j) (h0 : s0 i = s0 j) (t : ℕ) :
    jointPathV γ lam β s0 t i = jointPathV γ lam β s0 t j :=
  le_antisymm (jointPathV_rank γ lam β s0 hγ hl0 hl1 hβ hs0 hb.le h0.le t)
    (jointPathV_rank γ lam β s0 hγ hl0 hl1 hβ hs0 hb.ge h0.ge t)


/-- Concrete witness for `jointPathV_strict`, applied by name at two
households (`Fin 2`), `γ = 1`, constant rule `lam = 1`, patience
`1 / 2` against `1`, and initial shares `2 / 5` against `3 / 5`: the
poorer, less patient household `0` stays strictly poorer at every
date. -/
theorem jointPathV_strict_witness : ∀ t : ℕ,
    jointPathV 1 (fun _ : ℕ => (1 : ℝ)) ![1 / 2, 1] ![2 / 5, 3 / 5] t 0
      < jointPathV 1 (fun _ : ℕ => (1 : ℝ)) ![1 / 2, 1] ![2 / 5, 3 / 5] t 1 := by
  have hs0 : Simplex ![2 / 5, 3 / 5] :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hβ : ∀ k : Fin 2, (0 : ℝ) < ![(1 : ℝ) / 2, 1] k := by
    intro k
    fin_cases k <;> norm_num
  intro t
  exact jointPathV_strict 1 (fun _ : ℕ => (1 : ℝ)) ![1 / 2, 1]
    ![2 / 5, 3 / 5] (by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) hβ hs0 (by norm_num) (by norm_num) t

/-- NEGATIVE for `jointPathV_strict`, dropping the single named
hypothesis `hb` (`β i ≤ β j`). The model is the witness model with the
patience weights swapped, so the poorer household `0` is now the more
patient one; every other parameter is unchanged. At date `1` the
order has already reversed, so strict rank order is not kept. -/
theorem jointPathV_strict_NEGATIVE :
    ¬ jointPathV 1 (fun _ : ℕ => (1 : ℝ)) ![1, 1 / 2] ![2 / 5, 3 / 5] (0 + 1) 0
      < jointPathV 1 (fun _ : ℕ => (1 : ℝ)) ![1, 1 / 2] ![2 / 5, 3 / 5] (0 + 1) 1 := by
  show ¬ jointStep 1 1 ![1, 1 / 2] ![2 / 5, 3 / 5] 0
    < jointStep 1 1 ![1, 1 / 2] ![2 / 5, 3 / 5] 1
  have e : jointStep 1 1 ![1, 1 / 2] ![2 / 5, 3 / 5]
      = patienceStep ![1, 1 / 2] ![2 / 5, 3 / 5] :=
    issue_one 1 _ (by norm_num)
  rw [e]
  simp only [patienceStep, Fin.sum_univ_two]
  norm_num

end RankVarying

end

#print axioms RankVarying.jointPathV_rank
#print axioms RankVarying.jointPathV_strict
#print axioms RankVarying.jointPathV_tie
#print axioms RankVarying.jointPathV_strict_witness
#print axioms RankVarying.jointPathV_strict_NEGATIVE
