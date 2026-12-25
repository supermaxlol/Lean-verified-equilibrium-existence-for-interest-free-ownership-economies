/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import SpendDownOne

/-!

**Status: PROVED.**
# When the one-date spend-down applies (Stage 926)

Stage 915 proved the one-date plan optimal under conditions on the saving `s`. Here the
conditions are stated in terms of starting wealth alone, with `s` given by Stage 915's formula
`s = (β R W0 - y) / (R (1 + β))`.

* `first_cons`: the plan's first consumption is `(R W0 + y) / (R (1 + β))`, always positive.
* `spend_down_exists`: if `y ≤ β R W0` (wealth is large enough to save) and
  `(β R)^2 (R W0 + y) ≤ y R (1 + β)` (not so large that saving for two dates is better), the
  one-date plan with that `s` is optimal among all no-borrowing plans at every horizon.

So for a whole interval of starting wealth the optimal no-borrowing plan is known in closed form.
Below the interval the household consumes its wealth and then its grant (Stage 907). Above it,
Stage 920 covers longer plans.

**Not claimed here.** That the intervals for all lengths `n` cover every starting wealth.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace SpendDownOneExists
open ConstrainedEuler SpendDownOne

theorem first_cons (β R W0 y : ℝ) (hβ : 0 < β) (hR : 0 < R) :
    W0 - (β * R * W0 - y) / (R * (1 + β)) = (R * W0 + y) / (R * (1 + β)) := by
  have hne : R * (1 + β) ≠ 0 := by positivity
  field_simp
  ring

/-- **The one-date plan is optimal on an explicit interval of starting wealth.** -/
theorem spend_down_exists (β R W0 y : ℝ) (a : ℕ → ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hβR : β * R ≤ 1) (hy : 0 < y) (hlow : y ≤ β * R * W0)
    (hcap : (β * R) ^ 2 * (R * W0 + y) ≤ y * (R * (1 + β)))
    (ha : ∀ t, 0 ≤ a t) (hca : ∀ t, 0 < cons R W0 (fun _ => y) a t) (T : ℕ) :
    ∑ t ∈ range (T + 2), β ^ t * Real.log (cons R W0 (fun _ => y) a t) ≤
      ∑ t ∈ range (T + 2), β ^ t * Real.log
        (cons R W0 (fun _ => y) (plan ((β * R * W0 - y) / (R * (1 + β)))) t) := by
  have hq : 0 < β * R := mul_pos hβ hR
  have hW0 : 0 < W0 := by
    by_contra h
    have h := not_lt.1 h
    nlinarith
  have hden : 0 < R * (1 + β) := by positivity
  set s := (β * R * W0 - y) / (R * (1 + β)) with hsdef
  have hs : 0 ≤ s := div_nonneg (by linarith) hden.le
  have hc0eq : W0 - s = (R * W0 + y) / (R * (1 + β)) := first_cons β R W0 y hβ hR
  have hc0 : 0 < W0 - s := by rw [hc0eq]; positivity
  obtain ⟨key, heu0⟩ := explicit_saving β R W0 y hβ hR hc0
  have hc1 : 0 < R * s + y := by rw [key]; positivity
  have heu1 : β * R * (R * s + y) ≤ y := by
    rw [key, hc0eq]
    have e : β * R * (β * R * ((R * W0 + y) / (R * (1 + β)))) =
        (β * R) ^ 2 * (R * W0 + y) / (R * (1 + β)) := by ring
    rw [e, div_le_iff₀ hden]
    exact hcap
  exact spend_down_optimal β R W0 y s a hβ hβR hs hy hc0 hc1 heu0 heu1 ha hca T


/-- Backfill witness (Stage 926): `spend_down_exists` at `β = 1 / 2`,
`R = 1`, `W0 = 3`, `y = 1`, against the zero-saving plan at horizon
`T = 0`: the one-date plan (here saving `1 / 3`) is optimal. -/
theorem witness_spend_down_exists :
    ∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 3 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) t) ≤
      ∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 3 (fun _ : ℕ => (1 : ℝ))
          (plan (((1 / 2 : ℝ) * 1 * 3 - 1) / (1 * (1 + 1 / 2)))) t) := by
  refine spend_down_exists (1 / 2) 1 3 1 (fun _ : ℕ => (0 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ 0
  · intro t
    show (0 : ℝ) ≤ 0
    norm_num
  · intro t
    rcases t with _ | t
    · show 0 < ConstrainedEuler.cons (1 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) 0
      rw [ConstrainedEuler.cons_zero]
      norm_num
    · show 0 < ConstrainedEuler.cons (1 : ℝ) (3 : ℝ) (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) (t + 1)
      rw [ConstrainedEuler.cons_succ]
      norm_num

/-- Backfill NEGATIVE (Stage 926): dropping the named hypothesis `hcap`
(`(β R) ^ 2 * (R * W0 + y) ≤ y * (R * (1 + β))`) breaks
`spend_down_exists`: at `β = R = y = 1`, `W0 = 3` every other hypothesis
holds (`hlow` is `1 ≤ 3`, `hβR` is equality) but `hcap` is `4 ≤ 2`, and
over three dates the spreading plan `![4 / 3, 2 / 3, 0]` (flat consumption
`5 / 3`) beats the one-date plan (consumption `2, 2, 1`), since
`3 * log (5 / 3) > 2 * log 2`. -/
theorem spend_down_exists_NEGATIVE :
    ¬ (∑ t ∈ range 3, (1 : ℝ) ^ t *
          Real.log (cons 1 3 (fun _ : ℕ => (1 : ℝ))
            (fun t : ℕ => if t = 0 then (4 / 3 : ℝ)
              else if t = 1 then (2 / 3 : ℝ) else 0) t) ≤
        ∑ t ∈ range 3, (1 : ℝ) ^ t *
          Real.log (cons 1 3 (fun _ : ℕ => (1 : ℝ))
            (plan (((1 : ℝ) * 1 * 3 - 1) / (1 * (1 + 1)))) t)) := by
  intro h
  have hlt : 2 * Real.log 2 < 3 * Real.log (5 / 3 : ℝ) := by
    have h1 : Real.log (4 : ℝ) < Real.log (125 / 27 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have e1 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    have e2 : Real.log (125 / 27 : ℝ) = 3 * Real.log (5 / 3 : ℝ) := by
      rw [show (125 / 27 : ℝ) = (5 / 3 : ℝ) ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [e1, e2] at h1
    exact h1
  have hc0 : cons 1 3 (fun _ : ℕ => (1 : ℝ))
      (fun t : ℕ => if t = 0 then (4 / 3 : ℝ)
        else if t = 1 then (2 / 3 : ℝ) else 0) 0 = 5 / 3 := by
    rw [cons_zero]
    norm_num
  have hc1 : cons 1 3 (fun _ : ℕ => (1 : ℝ))
      (fun t : ℕ => if t = 0 then (4 / 3 : ℝ)
        else if t = 1 then (2 / 3 : ℝ) else 0) 1 = 5 / 3 := by
    rw [cons_succ]
    norm_num
  have hc2 : cons 1 3 (fun _ : ℕ => (1 : ℝ))
      (fun t : ℕ => if t = 0 then (4 / 3 : ℝ)
        else if t = 1 then (2 / 3 : ℝ) else 0) 2 = 5 / 3 := by
    rw [cons_succ]
    norm_num
  have hp0 : cons 1 3 (fun _ : ℕ => (1 : ℝ))
      (plan (((1 : ℝ) * 1 * 3 - 1) / (1 * (1 + 1)))) 0 = 2 := by
    rw [cons_zero]
    norm_num [plan]
  have hp1 : cons 1 3 (fun _ : ℕ => (1 : ℝ))
      (plan (((1 : ℝ) * 1 * 3 - 1) / (1 * (1 + 1)))) 1 = 2 := by
    rw [cons_succ]
    norm_num [plan]
  have hp2 : cons 1 3 (fun _ : ℕ => (1 : ℝ))
      (plan (((1 : ℝ) * 1 * 3 - 1) / (1 * (1 + 1)))) 2 = 1 := by
    rw [cons_succ]
    norm_num [plan]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [hc0, hc1, hc2, hp0, hp1, hp2] at h
  simp only [one_pow, one_mul, zero_add, Real.log_one, add_zero] at h
  linarith

end SpendDownOneExists

#print axioms SpendDownOneExists.first_cons
#print axioms SpendDownOneExists.spend_down_exists
#print axioms SpendDownOneExists.witness_spend_down_exists
#print axioms SpendDownOneExists.spend_down_exists_NEGATIVE
