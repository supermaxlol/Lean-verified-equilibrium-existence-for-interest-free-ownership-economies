/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StationaryHolder

/-!

**Status: NEGATIVE.**
# Ties at the top patience (Stage 919)

Stage 908 built the stationary state with one most patient household. Here several households
share the top patience: `β_i R = 1` for every `i` in a set `S`.

* `tie_stationary`: take any capital holdings `k_i ≥ 0` that are zero outside `S` and add up to
  `K`. Then each household in `S` holding `k_i` forever is optimal for it, and each household
  outside `S` (with `β_i R ≤ 1`) consuming its grant is optimal for it. Capital clears.
* `tie_split_free`: if two households tie at the top, then for every `θ ∈ [0, 1]` the split
  `(θ K, (1 - θ) K)` is such a stationary state. So the stationary state does not pin down how
  tied households share the capital.

So under the no-borrowing limit with ties, capital still goes only to the most patient. Among
them, the split is decided by history, not by the stationary conditions.

**Not claimed.** Which split is reached from given starting wealth.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace TopTieSplit
open ConstrainedEuler StationaryHolder

/-- **Any split among the tied top households is a stationary state.** -/
theorem tie_stationary {I : Type*} [Fintype I] (β : I → ℝ) (R : ℝ) (y k : I → ℝ)
    (S : Finset I) (hβ : ∀ i, 0 < β i) (hβ1 : ∀ i ∈ S, β i < 1) (htop : ∀ i ∈ S, β i * R = 1)
    (hle : ∀ i, β i * R ≤ 1) (hy : ∀ i, 0 < y i) (hk : ∀ i, 0 ≤ k i)
    (hout : ∀ i, i ∉ S → k i = 0) (hc : ∀ i ∈ S, 0 < (R - 1) * k i + y i) :
    (∑ i, k i = ∑ i ∈ S, k i) ∧
    (∀ i, i ∉ S → ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (y i) (fun _ => y i) a t) → ∀ T,
      ∑ t ∈ range (T + 1), β i ^ t * Real.log (cons R (y i) (fun _ => y i) a t) ≤
        ∑ t ∈ range (T + 1), β i ^ t * Real.log (y i)) ∧
    (∀ i ∈ S, ∀ a : ℕ → ℝ, (∀ t, 0 ≤ a t) →
      (∀ t, 0 < cons R (R * k i + y i) (fun _ => y i) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        β i ^ t * Real.log (cons R (R * k i + y i) (fun _ => y i) a t)) atTop (𝓝 U) →
      U ≤ (1 - β i)⁻¹ * Real.log ((R - 1) * k i + y i)) := by
  refine ⟨?_, fun i _ a ha hca T => ?_, fun i hi a ha hca U hU => ?_⟩
  · rw [← sum_subset (subset_univ S) (fun i _ h => hout i h)]
  · exact constant_grant_hand_to_mouth (β i) R (y i) a (hβ i) (hle i) (hy i) ha hca T
  · exact patient_holder_optimal (β i) R (y i) (k i) a (hβ i) (hβ1 i hi) (htop i hi) (hk i)
      (hc i hi) ha hca U hU

/-- **Two tied households: every split of the capital is stationary.** -/
theorem tie_split_free (b R y1 y2 K θ : ℝ) (hb : 0 < b) (hb1 : b < 1) (hbR : b * R = 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hK : 0 ≤ K) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) :
    ((∀ t, 0 < cons R (R * (θ * K) + y1) (fun _ => y1) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        b ^ t * Real.log (cons R (R * (θ * K) + y1) (fun _ => y1) a t)) atTop (𝓝 U) →
      U ≤ (1 - b)⁻¹ * Real.log ((R - 1) * (θ * K) + y1)) ∧
    ((∀ t, 0 < cons R (R * ((1 - θ) * K) + y2) (fun _ => y2) a t) → ∀ U,
      Tendsto (fun T : ℕ => ∑ t ∈ range T,
        b ^ t * Real.log (cons R (R * ((1 - θ) * K) + y2) (fun _ => y2) a t)) atTop (𝓝 U) →
      U ≤ (1 - b)⁻¹ * Real.log ((R - 1) * ((1 - θ) * K) + y2)) := by
  have hR1 : 1 ≤ R := by
    by_contra h
    have h := not_le.1 h
    nlinarith
  have hθK : 0 ≤ θ * K := mul_nonneg hθ0 hK
  have hθK' : 0 ≤ (1 - θ) * K := mul_nonneg (by linarith) hK
  refine ⟨fun hca U hU => ?_, fun hca U hU => ?_⟩
  · exact patient_holder_optimal b R y1 (θ * K) a hb hb1 hbR hθK
      (by nlinarith [mul_nonneg (sub_nonneg.2 hR1) hθK]) ha hca U hU
  · exact patient_holder_optimal b R y2 ((1 - θ) * K) a hb hb1 hbR hθK'
      (by nlinarith [mul_nonneg (sub_nonneg.2 hR1) hθK']) ha hca U hU

/-- Concrete witness for `tie_stationary`, applied by name at `I = Fin 2`,
`β = fun _ => 1 / 2`, `R = 2`, `y = fun _ => 1`,
`k = fun i => if i = 0 then 1 else 0`, `S = {0}`: total capital equals
capital held inside the tied top set (first conjunct). -/
theorem tie_stationary_witness :
    (∑ i : Fin 2, (if i = 0 then (1 : ℝ) else 0)) =
      ∑ i ∈ ({0} : Finset (Fin 2)), (if i = 0 then (1 : ℝ) else 0) :=
  (tie_stationary (fun _ : Fin 2 => (1 / 2 : ℝ)) 2 (fun _ : Fin 2 => (1 : ℝ))
    (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) ({0} : Finset (Fin 2))
    (fun _ => by norm_num) (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun i => by split <;> norm_num)
    (fun i hi => by
      rw [Finset.mem_singleton] at hi
      exact ite_eq_right hi)
    (fun i _ => by split <;> norm_num)).1

/-- NEGATIVE for `tie_stationary`, dropping the single named hypothesis
`hout` (holdings zero outside `S`) in the same model with
`k = fun _ => 1` in place of the supported holdings: `hβ`, `hβ1`, `htop`,
`hle`, `hy`, `hk` and `hc` still hold, but total capital `2` no longer
equals capital inside `S`, which is `1`. -/
theorem tie_stationary_NEGATIVE :
    ¬ (∑ _i : Fin 2, (1 : ℝ)) = ∑ _i ∈ ({0} : Finset (Fin 2)), (1 : ℝ) := by
  have hL : (∑ _i : Fin 2, (1 : ℝ)) = 2 := by
    rw [Fin.sum_univ_two]
    norm_num
  have hR : (∑ _i ∈ ({0} : Finset (Fin 2)), (1 : ℝ)) = 1 := by simp
  rw [hL, hR]
  norm_num

end TopTieSplit

#print axioms TopTieSplit.tie_stationary
#print axioms TopTieSplit.tie_split_free
#print axioms TopTieSplit.tie_stationary_witness
#print axioms TopTieSplit.tie_stationary_NEGATIVE
