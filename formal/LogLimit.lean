/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import LucasTransversality

/-!
# Log limit (Stage 1683)

Roadmap closure 1667--1696, Milestone 47, Stage 1683: `LogLimit`.
Integrated in v2.34. Classified
COMPOSE by the overlap audit. Stage 1682 excludes `σ = 1`; draft
Stage 1634 showed the log supergradient `1 / c` supports on
`x > 0` (Stage 297 `log_sg`) but fails the Stage 1119 domain
`x ≥ 0`. This stage proves log utility is the `σ → 1` limit of
the normalised CRRA family and that the supergradients converge
with it, so the log case is the continuous boundary of Stage
1682 -- interiorly, with the boundary failure unchanged.

**Results.** `crra_tendsto_log`: for `x > 0`,
`(x ^ (1 - σ) - 1) / (1 - σ) → Real.log x` as `σ → 1`, `σ ≠ 1`.
`supergradient_tendsto`: `c ^ (-σ) → c⁻¹` as `σ → 1`.
`log_supergradient_interior`: Stage 297 `log_sg` composed.

**Built on.** Mathlib `Real.hasStrictDerivAt_const_rpow` and
`HasDerivAt.tendsto_slope_zero` in proof; Stage 297
`LucasTransversality.log_sg`.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `x > 0`, `c > 0` | Supplied; interiority load-bearing |
| Utility limit and supergradient limit as `σ → 1` | Derived |
| Log support on `x > 0` | Derived (Stage 297) |
| Log support on `x ≥ 0` | False; NEGATIVE, as in Stage 1681 |
| Uniform convergence / interchange with path sums | Not claimed |

**NEGATIVE.** `log_limit_not_on_closed_domain_NEGATIVE`: the limit
does not repair the closed-domain failure -- at `c = 1` the log
candidate still fails at `x = 0`. Continuity in `σ` is interior
only.

**Non-vacuity.** `witness_concrete`: at `x = c = 1` both limits
are the log values `0` and `1`.

**Status: PROVED (COMPOSE).** The `σ = 1` hole in Stage 1682 is
filled as a limit, interiorly. Stage 1119 for log utility still
needs either a domain change to `x > 0` or interior comparison
consumption; that price is unchanged and named.

**Not claimed.** Log decentralisation on the Stage 1119 domain,
or convergence of discounted utility sums as `σ → 1`.
-/

namespace LogLimit

open Filter Topology

/-- Normalised CRRA utility, as in Stage 1682 (restated; sibling
drafts are not imported). -/
noncomputable def crraUtility (σ x : ℝ) : ℝ :=
  (x ^ (1 - σ) - 1) / (1 - σ)

/-- **Headline (COMPOSE).** Normalised CRRA utility tends to log
utility as `σ → 1` through `σ ≠ 1`, at interior `x`. -/
theorem crra_tendsto_log {x : ℝ} (hx : 0 < x) :
    Tendsto (fun σ : ℝ => crraUtility σ x) (𝓝[≠] 1)
      (𝓝 (Real.log x)) := by
  have hderiv : HasDerivAt (fun p : ℝ => x ^ p) (Real.log x) 0 := by
    have h := (Real.hasStrictDerivAt_const_rpow hx 0).hasDerivAt
    simpa using h
  have hslope := hderiv.tendsto_slope_zero
  have hfun : (fun σ : ℝ => crraUtility σ x)
      = (fun p : ℝ => p⁻¹ • (x ^ (0 + p) - x ^ (0 : ℝ))) ∘
        (fun σ : ℝ => 1 - σ) := by
    funext σ
    simp [crraUtility, div_eq_inv_mul]
  rw [hfun]
  apply Tendsto.comp hslope
  have hcont : ContinuousAt (fun σ : ℝ => 1 - σ) 1 :=
    continuousAt_const.sub continuousAt_id
  rw [tendsto_nhdsWithin_iff]
  refine ⟨by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hσ ⊢
  intro hcontra
  apply hσ
  linarith [hcontra]

/-- Supergradients converge with the utility: `c ^ (-σ) → c⁻¹`. -/
theorem supergradient_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ => c ^ (-σ)) (𝓝 1) (𝓝 c⁻¹) := by
  have hcont : Continuous fun σ : ℝ => Real.exp (-σ * Real.log c) :=
    Real.continuous_exp.comp (continuous_neg.mul continuous_const)
  have h := hcont.tendsto 1
  have heq : (fun σ : ℝ => c ^ (-σ))
      = fun σ : ℝ => Real.exp (-σ * Real.log c) := by
    funext σ
    rw [Real.rpow_def_of_pos hc]
    congr 1
    ring
  rw [heq]
  simpa [Real.rpow_neg_one, Real.exp_neg, Real.exp_log hc] using h

/-- Log support on the interior domain, Stage 297 composed. -/
theorem log_supergradient_interior {c : ℝ} (hc : 0 < c) :
    ∀ x : ℝ, 0 < x → Real.log x ≤ Real.log c + 1 / c * (x - c) :=
  fun x hx => LucasTransversality.log_sg x c hx hc

/-- **NEGATIVE.** The limit does not repair the closed domain:
log candidate at `c = 1` fails at `x = 0`. -/
theorem log_limit_not_on_closed_domain_NEGATIVE :
    ¬ ∀ x : ℝ, 0 ≤ x → Real.log x ≤ Real.log 1 + 1 * (x - 1) := by
  intro h
  have h0 := h 0 le_rfl
  simp only [Real.log_zero, Real.log_one] at h0
  norm_num at h0

/-- **Non-vacuity witness.** Both limits at `x = c = 1`. -/
theorem witness_concrete :
    Tendsto (fun σ : ℝ => crraUtility σ 1) (𝓝[≠] 1)
        (𝓝 (Real.log 1)) ∧
      Tendsto (fun σ : ℝ => (1 : ℝ) ^ (-σ)) (𝓝 1) (𝓝 (1 : ℝ)⁻¹) :=
  ⟨crra_tendsto_log one_pos, supergradient_tendsto one_pos⟩


/-- **Strict NEGATIVE: `hx` dropped.** At `x = 0` the normalised
CRRA utility does not tend to `Real.log 0` as `σ → 1` through
`σ ≠ 1`. From below it is `-1 / (1 - σ)`, below `-1` near `1`. -/
theorem x_zero_drop_NEGATIVE :
    ¬ Tendsto (fun σ : ℝ => crraUtility σ 0) (𝓝[≠] 1)
      (𝓝 (Real.log 0)) := by
  intro h
  rw [Metric.tendsto_nhdsWithin_nhds] at h
  obtain ⟨δ, hδ, hclose⟩ := h 1 one_pos
  set ε := min (δ / 2) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hεle : ε ≤ 1 / 2 := min_le_right _ _
  have hσne : (1 - ε : ℝ) ≠ 1 := by
    intro hcontra
    linarith
  have hdist : dist (1 - ε : ℝ) 1 < δ := by
    rw [Real.dist_eq]
    have : |1 - ε - 1| = ε := by
      rw [show (1 - ε - 1 : ℝ) = -ε by ring, abs_neg,
        abs_of_pos hε]
    rw [this]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hval := hclose hσne hdist
  have hcrra : crraUtility (1 - ε) 0 = -1 / ε := by
    unfold crraUtility
    rw [show (1 - (1 - ε) : ℝ) = ε by ring,
      Real.zero_rpow hε.ne']
    field_simp
    ring
  have hneg : (-1 / ε : ℝ) < 0 := by
    rw [neg_div]
    exact neg_lt_zero.mpr (by positivity)
  rw [hcrra, Real.log_zero, Real.dist_eq, sub_zero,
    abs_of_neg hneg] at hval
  have hge : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    nlinarith [hεle, hε]
  simp only [neg_div, neg_neg] at hval
  linarith

end LogLimit

#print axioms LogLimit.crra_tendsto_log
#print axioms LogLimit.supergradient_tendsto
#print axioms LogLimit.log_supergradient_interior
#print axioms LogLimit.log_limit_not_on_closed_domain_NEGATIVE
#print axioms LogLimit.witness_concrete

#print axioms LogLimit.x_zero_drop_NEGATIVE
