/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import RankPreservation

/-!
# Strict rank order on the joint path (Stage 901)

**Status: PROVED.**

Stage 897 showed weak rank order is kept. Here the strict version: a household that starts
strictly richer and is at least as patient stays strictly richer at every date. The grant pulls
shares together but never makes them cross or touch.

* `issue_strictMono`: issuance keeps strict order.
* `patience_strict`: saving keeps strict order when the richer household is at least as patient.
* `jointPath_strict`: strict order holds at every date.

**Not claimed.** Anything when the richer household is less patient.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace RankStrict

open VotedOwnership GrantSaving

variable {I : Type*} [Fintype I]

theorem issue_strictMono [Nonempty I] (γ lam : ℝ) (s : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    {i j : I} (h : s i < s j) : issue γ lam s i < issue γ lam s j := by
  have ei := issue_dev γ lam s i hγ
  have ej := issue_dev γ lam s j hγ
  have hr := rho_pos γ lam hγ hl0
  nlinarith [mul_lt_mul_of_pos_left h hr]

theorem patience_strict (β s : I → ℝ) (hβ : ∀ k, 0 < β k) (hs : Simplex s) {i j : I}
    (hb : β i ≤ β j) (h : s i < s j) : patienceStep β s i < patienceStep β s j := by
  have h1 : β i * s i ≤ β j * s i := mul_le_mul_of_nonneg_right hb (hs.1 i)
  have h2 : β j * s i < β j * s j := mul_lt_mul_of_pos_left h (hβ j)
  exact div_lt_div_of_pos_right (lt_of_le_of_lt h1 h2) (weight_pos β s hβ hs)

theorem jointPath_strict [Nonempty I] (γ lam : ℝ) (β s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam)
    (hl1 : lam ≤ 1) (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) {i j : I} (hb : β i ≤ β j)
    (h0 : s0 i < s0 j) (t : ℕ) : jointPath γ lam β s0 t i < jointPath γ lam β s0 t j := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    exact issue_strictMono γ lam _ hγ hl0
      (patience_strict β _ hβ (jointPath_simplex γ lam β s0 hγ hl0 hl1 hβ hs0 t) hb ih)

/-- Concrete witness. Equal patience one half, shares one quarter and three
quarters. The strict order holds after the patience step and at date two of
the joint path with issuance rate one and sold fraction one half. -/
theorem jointPath_strict_witness :
    patienceStep (fun _ : Fin 2 => (1 : ℝ) / 2)
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else 3 / 4) 0 <
      patienceStep (fun _ : Fin 2 => (1 : ℝ) / 2)
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else 3 / 4) 1 ∧
    jointPath 1 (1 / 2) (fun _ : Fin 2 => (1 : ℝ) / 2)
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else 3 / 4) 2 0 <
      jointPath 1 (1 / 2) (fun _ : Fin 2 => (1 : ℝ) / 2)
        (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else 3 / 4) 2 1 := by
  have hs : Simplex (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else 3 / 4) := by
    refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]; norm_num⟩
    fin_cases i <;> norm_num
  refine ⟨patience_strict (fun _ : Fin 2 => (1 : ℝ) / 2) (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else 3 / 4) (fun _ => by norm_num) hs le_rfl (by norm_num),
    jointPath_strict 1 (1 / 2) (fun _ : Fin 2 => (1 : ℝ) / 2) (fun i : Fin 2 => if i = 0 then (1 : ℝ) / 4 else 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by norm_num) hs le_rfl (by norm_num) 2⟩

/-- NEGATIVE. Drop the hypothesis that the richer household is at least as
patient. With patience one against one half and shares two fifths against
three fifths, the poorer but more patient household ends up strictly richer
after the patience step, so strict order is not kept. -/
theorem patience_strict_NEGATIVE :
    ¬ patienceStep (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / 2)
        (fun i : Fin 2 => if i = 0 then (2 : ℝ) / 5 else 3 / 5) 0 <
      patienceStep (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / 2)
        (fun i : Fin 2 => if i = 0 then (2 : ℝ) / 5 else 3 / 5) 1 := by
  simp only [patienceStep, Fin.sum_univ_two]
  norm_num

/-- Composition with Stage 897. At the same parameters the strict order of
this stage and the weak rank order of `RankPreservation.jointPath_rank`
hold together at every date. -/
theorem jointPath_strict_and_weak_composition [Nonempty I] (γ lam : ℝ)
    (β s0 : I → ℝ) (hγ : 0 ≤ γ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1)
    (hβ : ∀ k, 0 < β k) (hs0 : Simplex s0) {i j : I} (hb : β i ≤ β j)
    (h0 : s0 i < s0 j) (t : ℕ) :
    jointPath γ lam β s0 t i < jointPath γ lam β s0 t j ∧
      jointPath γ lam β s0 t i ≤ jointPath γ lam β s0 t j :=
  ⟨jointPath_strict γ lam β s0 hγ hl0 hl1 hβ hs0 hb h0 t,
    RankPreservation.jointPath_rank γ lam β s0 hγ hl0 hl1 hβ hs0 hb h0.le t⟩


end RankStrict

end

#print axioms RankStrict.issue_strictMono
#print axioms RankStrict.patience_strict
#print axioms RankStrict.jointPath_strict
#print axioms RankStrict.jointPath_strict_witness
#print axioms RankStrict.patience_strict_NEGATIVE
#print axioms RankStrict.jointPath_strict_and_weak_composition
