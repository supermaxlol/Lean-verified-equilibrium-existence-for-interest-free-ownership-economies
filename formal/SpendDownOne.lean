/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedEuler

/-!
# Spending down: a one-date saving plan that is optimal (Stage 915)

**Status: PARTIAL.**

Stage 907 showed that consuming the grant is optimal when starting wealth is small. When starting
wealth is larger, an impatient household (`β R ≤ 1`) saves for one date and then lives on its
grant. This stage proves that such a plan is optimal under the no-borrowing limit.

The plan saves `s` at date 0 and nothing after. It consumes `W0 - s`, then `R s + y`, then `y`
forever.

* `plan_cons_zero`, `plan_cons_one`, `plan_cons_late`: the consumption path of the plan.
* `spend_down_optimal`: if the Euler equation holds at date 0 and `β R (R s + y) ≤ y`, the plan
  beats every feasible no-borrowing plan at every horizon.
* `explicit_saving`: the date-0 Euler equation holds for
  `s = (β R W0 - y) / (R (1 + β))`.

So the saving rule is derived, not assumed: wealth above the grant is spent down, and the
household then holds no capital.

**Not claimed here.** Plans that save for more than one date (larger starting wealth).
-/

noncomputable section
open scoped BigOperators
open Finset

namespace SpendDownOne
open ConstrainedEuler

def plan (s : ℝ) : ℕ → ℝ := fun t => if t = 0 then s else 0

theorem plan_cons_zero (R W0 y s : ℝ) : cons R W0 (fun _ => y) (plan s) 0 = W0 - s := by
  rw [cons_zero]; simp [plan]

theorem plan_cons_one (R W0 y s : ℝ) : cons R W0 (fun _ => y) (plan s) 1 = R * s + y := by
  rw [cons_succ]; simp [plan]

theorem plan_cons_late (R W0 y s : ℝ) (t : ℕ) :
    cons R W0 (fun _ => y) (plan s) (t + 2) = y := by
  rw [cons_succ]; simp [plan]

/-- **The one-date spend-down plan is optimal.** -/
theorem spend_down_optimal (β R W0 y s : ℝ) (a : ℕ → ℝ) (hβ : 0 < β) (hβR : β * R ≤ 1)
    (hs : 0 ≤ s) (hy : 0 < y) (hc0 : 0 < W0 - s) (hc1 : 0 < R * s + y)
    (heu0 : β * R / (R * s + y) = 1 / (W0 - s)) (heu1 : β * R * (R * s + y) ≤ y)
    (ha : ∀ t, 0 ≤ a t) (hca : ∀ t, 0 < cons R W0 (fun _ => y) a t) (T : ℕ) :
    ∑ t ∈ range (T + 2), β ^ t * Real.log (cons R W0 (fun _ => y) a t) ≤
      ∑ t ∈ range (T + 2), β ^ t * Real.log (cons R W0 (fun _ => y) (plan s) t) := by
  have hb : ∀ t, 0 ≤ plan s t := fun t => by
    unfold plan; split_ifs <;> linarith
  have hcb : ∀ t, 0 < cons R W0 (fun _ => y) (plan s) t := by
    intro t
    rcases t with _ | _ | t
    · rw [plan_cons_zero]; exact hc0
    · rw [plan_cons_one]; exact hc1
    · rw [plan_cons_late]; exact hy
  have heu : ∀ t, β * R / cons R W0 (fun _ => y) (plan s) (t + 1) ≤
      1 / cons R W0 (fun _ => y) (plan s) t := by
    intro t
    rcases t with _ | t
    · rw [plan_cons_one, plan_cons_zero, heu0]
    · rcases t with _ | t
      · rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, plan_cons_late R W0 y s 0,
          show (0 + 1 : ℕ) = 1 from rfl, plan_cons_one]
        rw [div_le_div_iff₀ hy hc1]
        linarith
      · rw [show t + 1 + 1 + 1 = (t + 1) + 2 from rfl, plan_cons_late,
          show t + 1 + 1 = t + 2 from rfl, plan_cons_late]
        exact (div_le_div_iff_of_pos_right hy).2 hβR
  have hslack : ∀ t, 0 < plan s t → β * R / cons R W0 (fun _ => y) (plan s) (t + 1) =
      1 / cons R W0 (fun _ => y) (plan s) t := by
    intro t ht
    rcases t with _ | t
    · rw [plan_cons_one, plan_cons_zero, heu0]
    · simp [plan] at ht
  have h := kkt_bound β R W0 (fun _ => y) a (plan s) hβ hb ha hcb hca heu hslack (T + 1)
  have hend : plan s (T + 1) = 0 := by simp [plan]
  rw [hend, mul_zero, zero_div, add_zero] at h
  exact h

/-- **The saving that solves the date-0 Euler equation.** -/
theorem explicit_saving (β R W0 y : ℝ) (hβ : 0 < β) (hR : 0 < R)
    (hc0 : 0 < W0 - (β * R * W0 - y) / (R * (1 + β))) :
    R * ((β * R * W0 - y) / (R * (1 + β))) + y =
        β * R * (W0 - (β * R * W0 - y) / (R * (1 + β))) ∧
      β * R / (R * ((β * R * W0 - y) / (R * (1 + β))) + y) =
        1 / (W0 - (β * R * W0 - y) / (R * (1 + β))) := by
  set s := (β * R * W0 - y) / (R * (1 + β)) with hsdef
  have hne : R * (1 + β) ≠ 0 := by positivity
  have hs : s * (R * (1 + β)) = β * R * W0 - y := div_mul_cancel₀ _ hne
  have key : R * s + y = β * R * (W0 - s) := by linear_combination hs
  refine ⟨key, ?_⟩
  rw [key]
  have hβR : β * R ≠ 0 := by positivity
  field_simp

/-- Concrete witness for `spend_down_optimal`, applied by name at
`β = 1 / 2`, `R = 1`, `W0 = 5`, `y = 1`, saving `s = 1`, the
consume-everything plan `fun _ => 0` and horizon `T = 0`: the plan
consuming `4`, then `2`, then the grant beats consuming `5`, then the
grant. The date-0 Euler equation `heu0` is `(1 / 2) / 2 = 1 / 4` and
`heu1` holds with equality. -/
theorem spend_down_optimal_witness :
    ∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 5 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) t) ≤
      ∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 5 (fun _ : ℕ => (1 : ℝ)) (plan 1) t) :=
  spend_down_optimal (1 / 2) 1 5 1 1 (fun _ : ℕ => (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num)
    (fun t => by
      cases t with
      | zero => rw [cons_zero]; norm_num
      | succ t => rw [cons_succ]; norm_num) 0

/-- NEGATIVE for `spend_down_optimal`, dropping the single named
hypothesis `heu0` (the date-0 Euler equation) in the same model with
`W0 = 2` in place of `W0 = 5`, so `β * R / (R * s + y) = 1 / 4` while
`1 / (W0 - s) = 1`; `hβ`, `hβR`, `hs`, `hy`, `hc0`, `hc1` and `heu1`
still hold, and the consume-everything plan satisfies `ha` and `hca`.
At horizon `T = 0` it consumes `2`, then `1` and beats the spend-down
plan consuming `1`, then `2`. -/
theorem spend_down_optimal_NEGATIVE :
    ¬ ∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 2 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) t) ≤
      ∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 2 (fun _ : ℕ => (1 : ℝ)) (plan 1) t) := by
  have ha0 : cons 1 2 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) 0 = 2 := by
    rw [cons_zero]; norm_num
  have ha1 : cons 1 2 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) 1 = 1 := by
    show cons 1 2 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) (0 + 1) = 1
    rw [cons_succ]; norm_num
  have hp0 : cons 1 2 (fun _ : ℕ => (1 : ℝ)) (plan 1) 0 = 1 := by
    rw [plan_cons_zero]; norm_num
  have hp1 : cons 1 2 (fun _ : ℕ => (1 : ℝ)) (plan 1) 1 = 2 := by
    rw [plan_cons_one]; norm_num
  have hL : (∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 2 (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) t)) =
      Real.log 2 := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, ha0, ha1, Real.log_one]
  have hR : (∑ t ∈ range (0 + 2), (1 / 2 : ℝ) ^ t *
        Real.log (cons 1 2 (fun _ : ℕ => (1 : ℝ)) (plan 1) t)) =
      (1 / 2) * Real.log 2 := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, hp0, hp1, Real.log_one]
  intro hle
  rw [hL, hR] at hle
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end SpendDownOne

#print axioms SpendDownOne.plan_cons_zero
#print axioms SpendDownOne.plan_cons_one
#print axioms SpendDownOne.plan_cons_late
#print axioms SpendDownOne.spend_down_optimal
#print axioms SpendDownOne.explicit_saving
#print axioms SpendDownOne.spend_down_optimal_witness
#print axioms SpendDownOne.spend_down_optimal_NEGATIVE
