/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedEuler

/-!
# Hand-to-mouth under growing grants (Stage 913)

**Status: PROVED.**

In the issuance economy the equal part of new shares grows with the stock, so a household's
grant can grow over time. This stage takes grants `g_t = y (1 + γ)^t` with `y > 0`, `γ ≥ 0`.

* `growing_grant_hand_to_mouth`: under the no-borrowing limit, if `β R ≤ 1 + γ`, then consuming
  each grant and saving nothing is optimal at every horizon.
* `growing_grant_value`: the value of that plan is `Σ β^t (log y + t log (1 + γ))`.
* `growth_widens_hand_to_mouth`: the condition gets weaker as `γ` grows. A household that is
  hand-to-mouth at growth `γ` stays hand-to-mouth at any faster growth.

So faster growth of grants makes more households choose to hold no capital.

**Not claimed here.** That grants in the issuance economy grow at exactly `γ` (that needs the
equal part priced at a constant value per share), and what happens when `β R > 1 + γ`.
-/

noncomputable section
open scoped BigOperators
open Finset

namespace GrowingGrantHandToMouth
open ConstrainedEuler

def grant (y γ : ℝ) (t : ℕ) : ℝ := y * (1 + γ) ^ t

theorem grant_pos (y γ : ℝ) (hy : 0 < y) (hγ : 0 ≤ γ) (t : ℕ) : 0 < grant y γ t := by
  unfold grant; positivity

theorem htm_cons (R y γ : ℝ) (t : ℕ) :
    cons R y (grant y γ) (fun _ => 0) t = grant y γ t := by
  cases t with
  | zero => rw [cons_zero]; unfold grant; ring
  | succ t => rw [cons_succ]; ring

/-- **Consuming each growing grant is optimal when `β R ≤ 1 + γ`.** -/
theorem growing_grant_hand_to_mouth (β R y γ : ℝ) (a : ℕ → ℝ) (hβ : 0 < β) (hy : 0 < y)
    (hγ : 0 ≤ γ) (hβR : β * R ≤ 1 + γ) (ha : ∀ t, 0 ≤ a t)
    (hca : ∀ t, 0 < cons R y (grant y γ) a t) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (cons R y (grant y γ) a t) ≤
      ∑ t ∈ range (T + 1), β ^ t * Real.log (grant y γ t) := by
  have hg : ∀ t, 0 < grant y γ (t + 1) := fun t => grant_pos y γ hy hγ (t + 1)
  have hstep : ∀ t, β * R * grant y γ t ≤ grant y γ (t + 1) := fun t => by
    have hp := grant_pos y γ hy hγ t
    have : grant y γ (t + 1) = (1 + γ) * grant y γ t := by unfold grant; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hβR hp.le
  have hgrow0 : β * R * y ≤ grant y γ 1 := by
    have := hstep 0
    simpa [grant] using this
  have h := hand_to_mouth_optimal β R y (grant y γ) a hβ hy hg hgrow0
    (fun t => hstep (t + 1)) ha hca T
  have hc : ∀ t, cons R y (grant y γ) (fun _ => 0) t = grant y γ t := htm_cons R y γ
  simpa [hc] using h

theorem growing_grant_value (y γ : ℝ) (β : ℝ) (hy : 0 < y) (hγ : 0 ≤ γ) (T : ℕ) :
    ∑ t ∈ range (T + 1), β ^ t * Real.log (grant y γ t) =
      ∑ t ∈ range (T + 1), β ^ t * (Real.log y + t * Real.log (1 + γ)) := by
  refine sum_congr rfl fun t _ => ?_
  unfold grant
  rw [Real.log_mul hy.ne' (by positivity), Real.log_pow]

theorem growth_widens_hand_to_mouth (β R γ γ' : ℝ) (h : β * R ≤ 1 + γ) (hγ : γ ≤ γ') :
    β * R ≤ 1 + γ' := by linarith


/-- Concrete witness for `growing_grant_hand_to_mouth`, applied by name at
`β = 1 / 2`, `R = 2`, `y = 1`, `γ = 1`, the hand-to-mouth plan
`fun _ => 0` and horizon `T = 1`: consuming each growing grant is optimal
against that plan. -/
theorem growing_grant_hand_to_mouth_witness :
    ∑ t ∈ range (1 + 1), (1 / 2 : ℝ) ^ t *
        Real.log (cons 2 1 (grant 1 1) (fun _ : ℕ => (0 : ℝ)) t) ≤
      ∑ t ∈ range (1 + 1), (1 / 2 : ℝ) ^ t * Real.log (grant 1 1 t) :=
  growing_grant_hand_to_mouth (1 / 2) 2 1 1 (fun _ : ℕ => (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => by norm_num)
    (fun t => by
      rw [htm_cons]
      exact grant_pos 1 1 (by norm_num) (by norm_num) t) 1

/-- NEGATIVE for `growing_grant_hand_to_mouth`, dropping the single named
hypothesis `hβR` (`β * R ≤ 1 + γ`) in the same model with `R = 8` in place
of `R = 2`, so `β * R = 4 > 2 = 1 + γ`; `hβ`, `hy` and `hγ` still hold,
and the saving plan `a 0 = 1 / 4`, `a t = 0` for `t ≥ 1` satisfies `ha`
and `hca`. At horizon `T = 1` it consumes `3 / 4` then `4` and beats
consuming the grants `1` then `2`. -/
theorem growing_grant_hand_to_mouth_NEGATIVE :
    ¬ ∑ t ∈ range (1 + 1), (1 / 2 : ℝ) ^ t *
        Real.log (cons 8 1 (grant 1 1)
          (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) t) ≤
      ∑ t ∈ range (1 + 1), (1 / 2 : ℝ) ^ t * Real.log (grant 1 1 t) := by
  have hc0 : cons 8 1 (grant 1 1)
      (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) 0 = 3 / 4 := by
    norm_num [cons_zero]
  have hc1 : cons 8 1 (grant 1 1)
      (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) 1 = 4 := by
    have h := cons_succ 8 1 (grant 1 1)
      (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) 0
    rw [show (1 : ℕ) = 0 + 1 from rfl, h]
    norm_num [grant]
  have hL : (∑ t ∈ range (1 + 1), (1 / 2 : ℝ) ^ t *
        Real.log (cons 8 1 (grant 1 1)
          (fun t : ℕ => if t = 0 then (1 / 4 : ℝ) else 0) t)) =
      Real.log (3 / 4) + (1 / 2) * Real.log 4 := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
  have hR : (∑ t ∈ range (1 + 1), (1 / 2 : ℝ) ^ t *
        Real.log (grant 1 1 t)) = (1 / 2) * Real.log 2 := by
    norm_num [Finset.sum_range_succ, Finset.sum_range_one, grant, Real.log_one]
  intro hle
  rw [hL, hR] at hle
  have key : Real.log 2 < 2 * (Real.log (3 / 4 : ℝ) + (1 / 2) * Real.log 4) := by
    have e : 2 * (Real.log (3 / 4 : ℝ) + (1 / 2) * Real.log 4) =
        Real.log (9 / 4 : ℝ) := by
      have h1 : (2 : ℝ) * Real.log (3 / 4 : ℝ) = Real.log ((3 / 4 : ℝ) ^ 2) := by
        rw [Real.log_pow]
        push_cast
        ring
      calc 2 * (Real.log (3 / 4 : ℝ) + (1 / 2) * Real.log 4)
          = Real.log ((3 / 4 : ℝ) ^ 2) + Real.log 4 := by
            rw [← h1]
            ring
        _ = Real.log (9 / 4 : ℝ) := by
            rw [← Real.log_mul (by norm_num) (by norm_num)]
            norm_num
    rw [e]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end GrowingGrantHandToMouth

#print axioms GrowingGrantHandToMouth.grant_pos
#print axioms GrowingGrantHandToMouth.htm_cons
#print axioms GrowingGrantHandToMouth.growing_grant_hand_to_mouth
#print axioms GrowingGrantHandToMouth.growing_grant_value
#print axioms GrowingGrantHandToMouth.growth_widens_hand_to_mouth
#print axioms GrowingGrantHandToMouth.growing_grant_hand_to_mouth_witness
#print axioms GrowingGrantHandToMouth.growing_grant_hand_to_mouth_NEGATIVE
