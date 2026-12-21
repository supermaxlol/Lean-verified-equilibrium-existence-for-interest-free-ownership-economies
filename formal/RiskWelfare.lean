/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ExpectedWelfare
import DiscountedWelfare
import CorrelatedCRRA

/-!
# Welfare and risk sharing under idiosyncratic and correlated shocks (Stage 1048)

Households receive `c s i` in state `s`. Allocations exhaust output: `∑ i, c s i = Y s`.

* `aggregate_risk_uninsurable` (NEGATIVE): if output differs between two states, some household's
  consumption differs between them, under any allocation. Correlated risk cannot be shared away.
* `idiosyncratic_pooled`: if output is the same in every state, the equal split gives every
  household the same consumption in every state. Purely idiosyncratic risk can be removed
  entirely by pooling.
* `pooling_gain`: for one household with concave utility, removing its risk at the same mean
  weakly raises expected welfare (Stage 450's Jensen bound, restated).

Built on earlier stages: Stage 450's `expected_rule_bound` (`expected_bound_450`): expected
total welfare under any full-payout rule is at most that of equalising in every state. Stage
451's `discounted_bound` (`discounted_bound_451`): the same over time with discounting. Stage
598's `price_cov` (`price_cov_598`): correlated risk is priced through its covariance with
marginal utility.

**Not claimed here.** Welfare rankings across ownership rules in the dynamic stochastic economy.
-/

namespace RiskWelfare

open Finset BigOperators

variable {I S : Type*} [Fintype I]

theorem aggregate_risk_uninsurable {c : S → I → ℝ} {Y : S → ℝ} (hY : ∀ s, ∑ i, c s i = Y s)
    {s t : S} (hst : Y s ≠ Y t) : ∃ i, c s i ≠ c t i := by
  by_contra h
  push Not at h
  apply hst
  rw [← hY s, ← hY t]
  exact Finset.sum_congr rfl fun i _ => h i

theorem idiosyncratic_pooled {Y : S → ℝ} (hconst : ∀ s t, Y s = Y t) (s t : S) :
    Y s / Fintype.card I = Y t / Fintype.card I := by rw [hconst s t]

theorem pooling_gain {Ω : Type*} [Fintype Ω] (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u)
    (π c : Ω → ℝ) (hπ : ∀ s, 0 ≤ π s) (h1 : ∑ s, π s = 1) :
    ∑ s, π s * u (c s) ≤ u (∑ s, π s * c s) := by
  have := hu.le_map_sum (t := Finset.univ) (w := π) (p := c) (fun s _ => hπ s) h1
    (fun s _ => Set.mem_univ _)
  simpa [smul_eq_mul] using this

/-- Stage 450: equalising in every state attains the welfare bound. -/
alias expected_bound_450 := ExpectedWelfare.expected_rule_bound
/-- Stage 451: the discounted version. -/
alias discounted_bound_451 := DiscountedWelfare.discounted_bound
/-- Stage 598: correlated risk is priced by its covariance with marginal utility. -/
alias price_cov_598 := CorrelatedCRRA.price_cov

/-- Composition (fix-brief alias round): `pooling_gain` composed with Stage 450's
`expected_rule_bound` (`expected_bound_450`), applied in the proof, not merely cited. -/
theorem pooling_expected_composition {Ω Sh H : Type*} [Fintype Ω] [Fintype Sh] [Fintype H]
    [Nonempty H] (u : ℝ → ℝ) (hu : ConcaveOn ℝ Set.univ u) (π c : Ω → ℝ)
    (hπ : ∀ s, 0 ≤ π s) (h1 : ∑ s, π s = 1)
    (π' : Sh → ℝ) (hπ' : ∀ s, 0 ≤ π' s) (b d : Sh → H → ℝ) (T : Sh → ℝ)
    (hd : ∀ s, ∑ i, d s i = T s) :
    (∑ s, π s * u (c s) ≤ u (∑ s, π s * c s)) ∧
      ∑ s, π' s * ∑ i, u (b s i + d s i)
        ≤ ∑ s, π' s * (Fintype.card H * u ((∑ i, b s i + T s) / Fintype.card H)) :=
  ⟨pooling_gain u hu π c hπ h1, expected_bound_450 u hu π' hπ' b d T hd⟩

/-- Witness for `pooling_expected_composition`: `u = id`, `π = ![1/2, 1/2]`, `c = ![0, 2]`,
one state and one household with `b = 0`, `d = 1`, `T = 1`; hypotheses checked and the
composition applied. -/
theorem pooling_expected_composition_witness :
    ∃ (u : ℝ → ℝ) (π c : Fin 2 → ℝ), ConcaveOn ℝ Set.univ u ∧ (∀ s, 0 ≤ π s) ∧
      (∑ s, π s = 1) ∧ (∑ s, π s * u (c s) ≤ u (∑ s, π s * c s)) ∧
      ∑ s : Fin 1, (1 : ℝ) * ∑ i : Fin 1,
          u ((0 : Fin 1 → Fin 1 → ℝ) s i + (fun _ _ => (1 : ℝ)) s i)
        ≤ ∑ s : Fin 1, (1 : ℝ) * ((Fintype.card (Fin 1) : ℝ) *
            u (((∑ i, (0 : Fin 1 → Fin 1 → ℝ) s i) + 1) / Fintype.card (Fin 1))) := by
  have hu : ConcaveOn ℝ (Set.univ : Set ℝ) (id : ℝ → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => by simp [smul_eq_mul]⟩
  have hπ : ∀ s, 0 ≤ (![1 / 2, 1 / 2] : Fin 2 → ℝ) s :=
    fun s => by fin_cases s <;> norm_num
  have h1 : ∑ s, (![1 / 2, 1 / 2] : Fin 2 → ℝ) s = 1 := by
    norm_num [Fin.sum_univ_two]
  refine ⟨id, ![1 / 2, 1 / 2], ![0, 2], hu, hπ, h1, ?_⟩
  exact pooling_expected_composition (Ω := Fin 2) (Sh := Fin 1) (H := Fin 1)
    id hu ![1 / 2, 1 / 2] ![0, 2] hπ h1
    (fun _ => 1) (fun _ => by norm_num) 0 (fun _ _ => 1) (fun _ => 1)
    (fun s => by simp)

/-- NEGATIVE for the lemma `pooling_gain` only (its hypotheses are `hu`, `hπ`, `h1`):
dropping `hu` (concavity) and keeping `hπ` and `h1` breaks pooling. At `u x = x ^ 2`,
`π = ![1/2, 1/2]`, `c = ![0, 2]` the pooling inequality reads `2 ≤ 1`, false. The stage
composition's own NEGATIVE is `pooling_expected_composition_NEGATIVE_dropping_hu`. -/
theorem pooling_gain_NEGATIVE :
    ¬ ∀ (u : ℝ → ℝ) (π c : Fin 2 → ℝ), (∀ s, 0 ≤ π s) → ∑ s, π s = 1 →
      ∑ s, π s * u (c s) ≤ u (∑ s, π s * c s) := by
  intro h
  have h1 := h (fun x => x ^ 2) ![1 / 2, 1 / 2] ![0, 2]
    (fun s => by fin_cases s <;> norm_num) (by norm_num [Fin.sum_univ_two])
  norm_num [Fin.sum_univ_two] at h1

/-- NEGATIVE for `pooling_expected_composition`: dropping its named hypothesis `hu`
(concavity) and keeping `hπ`, `h1`, `hπ'` and `hd`, the composed conclusion fails: at
`u x = x ^ 2`, `π = ![1/2, 1/2]`, `c = ![0, 2]` the pooling leg reads `2 ≤ 1`. -/
theorem pooling_expected_composition_NEGATIVE_dropping_hu :
    ¬ ∀ (u : ℝ → ℝ) (π c : Fin 2 → ℝ), (∀ s, 0 ≤ π s) → ∑ s, π s = 1 →
      ∀ π' : Fin 1 → ℝ, (∀ s, 0 ≤ π' s) → ∀ (b d : Fin 1 → Fin 1 → ℝ) (T : Fin 1 → ℝ),
      (∀ s, ∑ i, d s i = T s) →
      (∑ s, π s * u (c s) ≤ u (∑ s, π s * c s)) ∧
        ∑ s, π' s * ∑ i, u (b s i + d s i)
          ≤ ∑ s, π' s * (Fintype.card (Fin 1) * u ((∑ i, b s i + T s) / Fintype.card (Fin 1))) := by
  intro h
  have h1 := (h (fun x => x ^ 2) ![1 / 2, 1 / 2] ![0, 2]
    (fun s => by fin_cases s <;> norm_num) (by norm_num [Fin.sum_univ_two])
    (fun _ => 1) (fun _ => by norm_num) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
    (fun _ => by simp)).1
  norm_num [Fin.sum_univ_two] at h1

end RiskWelfare

#print axioms RiskWelfare.aggregate_risk_uninsurable
#print axioms RiskWelfare.idiosyncratic_pooled
#print axioms RiskWelfare.pooling_gain
#print axioms RiskWelfare.expected_bound_450
#print axioms RiskWelfare.discounted_bound_451
#print axioms RiskWelfare.price_cov_598
#print axioms RiskWelfare.pooling_expected_composition
#print axioms RiskWelfare.pooling_expected_composition_witness
#print axioms RiskWelfare.pooling_gain_NEGATIVE
#print axioms RiskWelfare.pooling_expected_composition_NEGATIVE_dropping_hu
