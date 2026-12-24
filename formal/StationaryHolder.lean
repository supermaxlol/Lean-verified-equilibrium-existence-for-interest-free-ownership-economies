/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ConstrainedEuler

/-!
# Who holds capital under the no-borrowing limit (Stage 908)

**Status: PARTIAL.**

Stage 907 gave a test for optimal saving with the no-borrowing limit. This stage applies it to
a stationary economy with a constant gross return `R` and a constant grant `y_i` to each
household. The result has the shape of Becker's (1980) steady state for economies with
heterogeneous patience.

* `holder_cons`: a household that holds the capital `K` at every date, starting with wealth
  `R K + y`, consumes `(R - 1) K + y` at every date.
* `patient_holder_optimal`: if `β R = 1`, that plan is optimal among all no-borrowing plans.
  Its value is `log((R - 1) K + y) / (1 - β)`.
* `stationary_forces_rate`: a household that saves a positive amount and consumes a constant
  amount, while meeting the Euler condition with equality, has `β R = 1`. So only the most
  patient households can hold capital in a stationary state.
* `stationary_ownership`: let household `i0` have `β_{i0} R = 1`, and every household have
  `β_i R ≤ 1`. Then `i0` holding all the capital `K`, and every other household consuming its
  grant and holding nothing, is optimal for each household, and the capital is held:
  savings add up to `K`.

So under the no-borrowing limit, ownership of capital concentrates in the most patient
households. Less patient households live on their grants. The grant is what keeps their
consumption positive, and the equal-grant floor of Stages 885 and 909 is their only holding.

**Not claimed.** The return `R` and grants `y_i` are given, not cleared against production
here (Stage 878 gives `β (1 + π) = 1` for the stationary economy). Ties at the top patience and
households that start above their grant are not treated. Convergence to this state from other
starting wealth is open.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace StationaryHolder
open ConstrainedEuler

theorem holder_cons (R y K : ℝ) (t : ℕ) :
    cons R (R * K + y) (fun _ => y) (fun _ => K) t = (R - 1) * K + y := by
  cases t with
  | zero => rw [cons_zero]; ring
  | succ t => rw [cons_succ]; ring

/-- **Holding the capital is optimal for a household with `β R = 1`.** -/
theorem patient_holder_optimal (β R y K : ℝ) (a : ℕ → ℝ) (hβ : 0 < β) (hβ1 : β < 1)
    (hβR : β * R = 1) (hK : 0 ≤ K) (hc : 0 < (R - 1) * K + y)
    (ha : ∀ t, 0 ≤ a t) (hca : ∀ t, 0 < cons R (R * K + y) (fun _ => y) a t) (U : ℝ)
    (hU : Tendsto (fun T : ℕ => ∑ t ∈ range T,
      β ^ t * Real.log (cons R (R * K + y) (fun _ => y) a t)) atTop (𝓝 U)) :
    U ≤ (1 - β)⁻¹ * Real.log ((R - 1) * K + y) := by
  have hpos : ∀ t, 0 < cons R (R * K + y) (fun _ => y) (fun _ => K) t := fun t => by
    rw [holder_cons]; exact hc
  have heq : ∀ t, β * R / cons R (R * K + y) (fun _ => y) (fun _ => K) (t + 1) =
      1 / cons R (R * K + y) (fun _ => y) (fun _ => K) t := fun t => by
    rw [holder_cons, holder_cons, hβR]
  have hV : Tendsto (fun T : ℕ => ∑ t ∈ range T,
      β ^ t * Real.log (cons R (R * K + y) (fun _ => y) (fun _ => K) t)) atTop
      (𝓝 ((1 - β)⁻¹ * Real.log ((R - 1) * K + y))) := by
    have e : (fun T : ℕ => ∑ t ∈ range T,
        β ^ t * Real.log (cons R (R * K + y) (fun _ => y) (fun _ => K) t)) =
        fun T : ℕ => ∑ t ∈ range T, β ^ t * Real.log ((R - 1) * K + y) := by
      funext T
      exact sum_congr rfl fun t _ => by rw [holder_cons]
    rw [e]
    exact ((hasSum_geometric_of_lt_one hβ.le hβ1).mul_right
      (Real.log ((R - 1) * K + y))).tendsto_sum_nat
  have hend : Tendsto (fun T : ℕ => β ^ T * K /
      cons R (R * K + y) (fun _ => y) (fun _ => K) T) atTop (𝓝 0) := by
    have e : (fun T : ℕ => β ^ T * K / cons R (R * K + y) (fun _ => y) (fun _ => K) T) =
        fun T : ℕ => β ^ T * K / ((R - 1) * K + y) := by
      funext T
      rw [holder_cons]
    rw [e]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ1).mul_const K).div_const
      ((R - 1) * K + y)
  exact kkt_optimal β R (R * K + y) (fun _ => y) a (fun _ => K) hβ (fun _ => hK) ha hpos hca
    (fun t => (heq t).le) (fun t _ => heq t) U _ hU hV hend

/-- **Only `β R = 1` is compatible with holding capital at a constant consumption.** -/
theorem stationary_forces_rate (β R c : ℝ) (hc : 0 < c)
    (heq : β * R / c = 1 / c) : β * R = 1 := by
  have := congrArg (· * c) heq
  simp only [div_mul_cancel₀ _ hc.ne'] at this
  exact this

/-- **The stationary ownership state.** The most patient household holds the capital; the
others consume their grants and hold nothing. Each plan is optimal for its household. -/
theorem stationary_ownership {I : Type*} [Fintype I] [DecidableEq I] (β : I → ℝ) (R : ℝ)
    (y : I → ℝ) (i0 : I) (K : ℝ) (hβ : ∀ i, 0 < β i) (hβ1 : β i0 < 1) (h0 : β i0 * R = 1)
    (hle : ∀ i, β i * R ≤ 1) (hy : ∀ i, 0 < y i) (hK : 0 ≤ K)
    (hc : 0 < (R - 1) * K + y i0) :
    (∑ i, (if i = i0 then K else 0) = K) ∧
    (∀ i, i ≠ i0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * K + y i0) (fun _ => y i0) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i0 ^ t * Real.log (cons R (R * K + y i0) (fun _ => y i0) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i0)⁻¹ * Real.log ((R - 1) * K + y i0)) := by
  refine ⟨by simp, fun i _ a ha hca T => ?_, fun a ha hca U hU => ?_⟩
  · exact constant_grant_hand_to_mouth (β i) R (y i) a (hβ i) (hle i) (hy i) ha hca T
  · exact patient_holder_optimal (β i0) R (y i0) K a (hβ i0) hβ1 h0 hK hc ha hca U hU


/-- Concrete witness for `stationary_ownership`, applied by name at two
households (`Fin 2`), patience `![1 / 2, 1 / 4]`, return `R = 2`,
grants `![1, 1]`, most patient household `i0 = 0` (so `β i0 * R = 1`),
and capital `K = 1`: capital clears with household `0` holding it,
household `1` optimally consumes its grant, and holding is optimal
for household `0`. -/
theorem stationary_ownership_witness :
    (∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0) = 1) ∧
    (∀ i : Fin 2, i ≠ 0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) → ∀ T : ℕ,
      ∑ t ∈ range (T + 1), ![1 / 2, 1 / 4] i ^ t *
          Real.log (cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) ≤
        ∑ t ∈ range (T + 1), ![1 / 2, 1 / 4] i ^ t * Real.log (![1, 1] i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t) →
      ∀ U : ℝ,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        ![1 / 2, 1 / 4] 0 ^ t *
          Real.log (cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t))
        atTop (𝓝 U) →
      U ≤ (1 - ![1 / 2, 1 / 4] 0)⁻¹ * Real.log ((2 - 1) * 1 + ![1, 1] 0)) := by
  have hβ : ∀ i : Fin 2, (0 : ℝ) < ![(1 : ℝ) / 2, 1 / 4] i := by
    intro i
    fin_cases i <;> norm_num
  have hle : ∀ i : Fin 2, ![(1 : ℝ) / 2, 1 / 4] i * 2 ≤ 1 := by
    intro i
    fin_cases i <;> norm_num
  have hy : ∀ i : Fin 2, (0 : ℝ) < ![(1 : ℝ), 1] i := by
    intro i
    fin_cases i <;> norm_num
  exact stationary_ownership ![(1 : ℝ) / 2, 1 / 4] 2 ![(1 : ℝ), 1] 0 1 hβ
    (by norm_num) (by norm_num) hle hy (by norm_num) (by norm_num)

/-- NEGATIVE for `stationary_ownership`, dropping the single named
hypothesis `hle` (`∀ i, β i * R ≤ 1`). The model is the witness model
with household `1`'s patience raised to `2`, so `β 1 * R = 4`; every
other parameter is unchanged. Household `1` no longer optimally
consumes its grant: saving `1 / 2` at date `0` and nothing after
gives utility `log 2 > 0` to date `1`, against `0` hand-to-mouth. -/
theorem stationary_ownership_NEGATIVE :
    ¬ ((∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0) = 1) ∧
    (∀ i : Fin 2, i ≠ 0 → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) → ∀ T : ℕ,
      ∑ t ∈ range (T + 1), ![1 / 2, 2] i ^ t *
          Real.log (cons 2 (![1, 1] i) (fun _ : ℕ => ![1, 1] i) a t) ≤
        ∑ t ∈ range (T + 1), ![1 / 2, 2] i ^ t * Real.log (![1, 1] i)) ∧
    (∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t) →
      ∀ U : ℝ,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        ![1 / 2, 2] 0 ^ t *
          Real.log (cons 2 (2 * 1 + ![1, 1] 0) (fun _ : ℕ => ![1, 1] 0) a t))
        atTop (𝓝 U) →
      U ≤ (1 - ![1 / 2, 2] 0)⁻¹ * Real.log ((2 - 1) * 1 + ![1, 1] 0))) := by
  have ha : ∀ t : ℕ, 0 ≤ (fun t : ℕ => if t = 0 then (1 : ℝ) / 2 else 0) t := by
    intro t
    show (0 : ℝ) ≤ if t = 0 then (1 : ℝ) / 2 else 0
    split_ifs <;> norm_num
  have hca : ∀ t : ℕ, 0 < cons 2 (![1, 1] 1) (fun _ : ℕ => ![1, 1] 1)
      (fun t : ℕ => if t = 0 then (1 : ℝ) / 2 else 0) t := by
    intro t
    cases t with
    | zero =>
      rw [cons_zero]
      norm_num
    | succ t =>
      cases t with
      | zero =>
        rw [cons_succ]
        norm_num
      | succ t =>
        rw [cons_succ]
        simp
  have hcons0 : cons 2 1 (fun _ : ℕ => (1 : ℝ))
      (fun t : ℕ => if t = 0 then (1 : ℝ) / 2 else 0) 0 = 1 / 2 := by
    rw [cons_zero]
    norm_num
  have hcons1 : cons 2 1 (fun _ : ℕ => (1 : ℝ))
      (fun t : ℕ => if t = 0 then (1 : ℝ) / 2 else 0) 1 = 2 := by
    show cons 2 1 (fun _ : ℕ => (1 : ℝ))
      (fun t : ℕ => if t = 0 then (1 : ℝ) / 2 else 0) (0 + 1) = 2
    rw [cons_succ]
    norm_num
  have hsum : ∑ t ∈ range (1 + 1), ![1 / 2, 2] 1 ^ t *
        Real.log (cons 2 (![1, 1] 1) (fun _ : ℕ => ![1, 1] 1)
          (fun t : ℕ => if t = 0 then (1 : ℝ) / 2 else 0) t)
      = Real.log (1 / 2) + 2 * Real.log 2 := by
    norm_num [Finset.sum_range_succ, hcons0, hcons1]
  have hrhs : ∑ t ∈ range (1 + 1), ![1 / 2, 2] 1 ^ t *
      Real.log (![1, 1] 1) = 0 := by
    norm_num [Finset.sum_range_succ]
  have hlog : Real.log (1 / 2) + 2 * Real.log 2 = Real.log 2 := by
    rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) by
      rw [Real.log_pow]
      norm_num, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  intro h
  have hspec := h.2.1 1 (by decide)
    (fun t : ℕ => if t = 0 then (1 : ℝ) / 2 else 0) ha hca 1
  rw [hsum, hrhs, hlog] at hspec
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end StationaryHolder

#print axioms StationaryHolder.holder_cons
#print axioms StationaryHolder.patient_holder_optimal
#print axioms StationaryHolder.stationary_forces_rate
#print axioms StationaryHolder.stationary_ownership
#print axioms StationaryHolder.stationary_ownership_witness
#print axioms StationaryHolder.stationary_ownership_NEGATIVE
