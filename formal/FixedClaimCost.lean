import Mathlib

/-!
Stage 267: a fixed claim layered on ownership is strictly costly under log utility.

**Status: PROVED.**

Setting of stage 266: states `S`, probabilities `π s > 0`, output `Y s > 0`, state prices
`π s / Y s`, a household of wealth `w` with expected log utility.

* `equity_strictly_optimal` — any affordable bundle that differs from the ownership bundle
  `w * Y s` in some state gives strictly lower expected utility;
* `fixed_claim_differs` — if output varies across states, a bundle `a * Y s - b` with
  `b ≠ 0` (ownership plus a fixed payment or receipt) is never the ownership bundle;
* `fixed_claim_strictly_worse` — hence both the payer (`b > 0`) and the receiver (`b < 0`)
  of a fixed claim are strictly worse off than with the ownership bundle of equal cost.
-/

noncomputable section

open Finset BigOperators

namespace FixedClaimCost

variable {S : Type*} [Fintype S]

theorem equity_strictly_optimal (π Y x : S → ℝ) (w : ℝ) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hY : ∀ s, 0 < Y s) (hw : 0 < w) (hx : ∀ s, 0 < x s)
    (hbud : ∑ s, π s / Y s * x s ≤ w) (s0 : S) (hne : x s0 ≠ w * Y s0) :
    ∑ s, π s * Real.log (x s) < ∑ s, π s * Real.log (w * Y s) := by
  have e : ∀ s, π s * (x s / (w * Y s) - 1) = π s / Y s * x s / w - π s := by
    intro s
    have := (hY s).ne'
    have := hw.ne'
    field_simp
  have hterm : ∀ s, π s * Real.log (x s)
      ≤ π s * Real.log (w * Y s) + (π s / Y s * x s / w - π s) := by
    intro s
    have hwy : 0 < w * Y s := mul_pos hw (hY s)
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hx s) hwy)
    rw [Real.log_div (hx s).ne' hwy.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hπ s).le
    rw [e s] at h2
    linarith
  have hstrict : π s0 * Real.log (x s0)
      < π s0 * Real.log (w * Y s0) + (π s0 / Y s0 * x s0 / w - π s0) := by
    have hwy : 0 < w * Y s0 := mul_pos hw (hY s0)
    have hr : x s0 / (w * Y s0) ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq hwy.ne'] at h
      exact hne h
    have h1 := Real.log_lt_sub_one_of_pos (div_pos (hx s0) hwy) hr
    rw [Real.log_div (hx s0).ne' hwy.ne'] at h1
    have h2 := mul_lt_mul_of_pos_left h1 (hπ s0)
    rw [e s0] at h2
    linarith
  have hsum := Finset.sum_lt_sum (fun s (_ : s ∈ Finset.univ) => hterm s)
    ⟨s0, Finset.mem_univ s0, hstrict⟩
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, hπ1] at hsum
  have h3 : (∑ s, π s / Y s * x s) / w ≤ 1 := (div_le_one hw).2 hbud
  linarith

theorem fixed_claim_differs (Y : S → ℝ) (a b w : ℝ) (hb : b ≠ 0) (s1 s2 : S)
    (hvar : Y s1 ≠ Y s2) : ∃ s0, a * Y s0 - b ≠ w * Y s0 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon s1
  have h2 := hcon s2
  have h3 : (a - w) * (Y s1 - Y s2) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · have ha : a = w := by linarith
    rw [ha] at h1
    exact hb (by linarith)
  · exact hvar (by linarith)

/-- **Cost of a fixed claim.** -/
theorem fixed_claim_strictly_worse (π Y : S → ℝ) (a b w : ℝ) (hπ : ∀ s, 0 < π s)
    (hπ1 : ∑ s, π s = 1) (hY : ∀ s, 0 < Y s) (hw : 0 < w) (hb : b ≠ 0) (s1 s2 : S)
    (hvar : Y s1 ≠ Y s2) (hx : ∀ s, 0 < a * Y s - b)
    (hbud : ∑ s, π s / Y s * (a * Y s - b) ≤ w) :
    ∑ s, π s * Real.log (a * Y s - b) < ∑ s, π s * Real.log (w * Y s) := by
  obtain ⟨s0, hs0⟩ := fixed_claim_differs Y a b w hb s1 s2 hvar
  exact equity_strictly_optimal π Y (fun s => a * Y s - b) w hπ hπ1 hY hw hx hbud s0 hs0

/-- Non-vacuity witness for `fixed_claim_strictly_worse`: probabilities
`1/2, 1/2`, output `2, 4`, fixed claim `a = 1`, `b = 1`, wealth `w = 3/4`.
The bundle `![1, 3]` is positive and costs `5/8 ≤ 3/4`; every hypothesis
holds and the headline is applied. -/
theorem witness_fixed_claim_strictly_worse :
    (∀ s, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s = 1) ∧
    (∀ s, 0 < (![2, 4] : Fin 2 → ℝ) s) ∧ (0 : ℝ) < 3 / 4 ∧ (1 : ℝ) ≠ 0 ∧
    (![2, 4] : Fin 2 → ℝ) 0 ≠ (![2, 4] : Fin 2 → ℝ) 1 ∧
    (∀ s, 0 < 1 * (![2, 4] : Fin 2 → ℝ) s - 1) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s / (![2, 4] : Fin 2 → ℝ) s
        * (1 * (![2, 4] : Fin 2 → ℝ) s - 1) ≤ 3 / 4) ∧
    ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log (1 * (![2, 4] : Fin 2 → ℝ) s - 1)
      < ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log (3 / 4 * (![2, 4] : Fin 2 → ℝ) s) := by
  have hπ : ∀ s, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hπ1 : ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s = 1 := by
    norm_num [Fin.sum_univ_two]
  have hY : ∀ s, 0 < (![2, 4] : Fin 2 → ℝ) s := by
    intro s; fin_cases s <;> norm_num
  have hvar : (![2, 4] : Fin 2 → ℝ) 0 ≠ (![2, 4] : Fin 2 → ℝ) 1 := by norm_num
  have hx : ∀ s, 0 < 1 * (![2, 4] : Fin 2 → ℝ) s - 1 := by
    intro s; fin_cases s <;> norm_num
  have hbud : ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s / (![2, 4] : Fin 2 → ℝ) s
      * (1 * (![2, 4] : Fin 2 → ℝ) s - 1) ≤ 3 / 4 := by
    norm_num [Fin.sum_univ_two]
  exact ⟨hπ, hπ1, hY, by norm_num, by norm_num, hvar, hx, hbud,
    fixed_claim_strictly_worse _ _ 1 1 (3 / 4) hπ hπ1 hY (by norm_num)
      (by norm_num) 0 1 hvar hx hbud⟩

/-- NEGATIVE for `fixed_claim_strictly_worse`, dropping the named hypothesis
`hb : b ≠ 0`. With `a = w = 1/2` and `b = 0` in the same two-state model,
every other hypothesis holds, but the bundle is the ownership bundle, so
the strict utility loss fails. -/
theorem fixed_claim_strictly_worse_NEGATIVE :
    (∀ s, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) s) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s = 1) ∧
    (∀ s, 0 < (![2, 4] : Fin 2 → ℝ) s) ∧ (0 : ℝ) < 1 / 2 ∧
    ¬ ((0 : ℝ) ≠ 0) ∧
    (![2, 4] : Fin 2 → ℝ) 0 ≠ (![2, 4] : Fin 2 → ℝ) 1 ∧
    (∀ s, 0 < 1 / 2 * (![2, 4] : Fin 2 → ℝ) s - 0) ∧
    (∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s / (![2, 4] : Fin 2 → ℝ) s
        * (1 / 2 * (![2, 4] : Fin 2 → ℝ) s - 0) ≤ 1 / 2) ∧
    ¬ ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log (1 / 2 * (![2, 4] : Fin 2 → ℝ) s - 0)
      < ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s
        * Real.log (1 / 2 * (![2, 4] : Fin 2 → ℝ) s) := by
  refine ⟨fun s => by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two],
    fun s => by fin_cases s <;> norm_num, by norm_num, by norm_num,
    by norm_num, fun s => by fin_cases s <;> norm_num,
    by norm_num [Fin.sum_univ_two], ?_⟩
  intro h
  simp at h

end FixedClaimCost

end

#print axioms FixedClaimCost.equity_strictly_optimal
#print axioms FixedClaimCost.fixed_claim_differs
#print axioms FixedClaimCost.fixed_claim_strictly_worse
#print axioms FixedClaimCost.witness_fixed_claim_strictly_worse
#print axioms FixedClaimCost.fixed_claim_strictly_worse_NEGATIVE
