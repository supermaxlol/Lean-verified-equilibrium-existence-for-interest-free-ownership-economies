/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import FactorShares

/-!
# Many households (Stage 931)

**Status: PROVED.**

Stages 909 and 928 give closed forms that depend on the number of households `n`. This stage
asks what happens as `n` grows.

* `holder_share_falls`, `holder_share_limit`: the holder's fraction of consumption,
  `α + (1 - α) / n` (Stage 928), falls as `n` rises and tends to `α`, the capital share.
* `saver_share_limit`: the single saver's ownership share,
  `((1 + λ γ) + (1 - λ) γ / n) / (1 + γ)` (Stage 909), tends to `(1 + λ γ) / (1 + γ)`.
* `floor_limit`: the floor `(1 - λ) γ / n / (1 + γ)` held by each other household tends to `0`.

So in a large economy the holder keeps a fixed fraction of consumption and of ownership, while
each other household's floor shrinks toward zero. The floor protects every household from
vanishing at any finite `n`. Its size per household does not survive a large `n`.

**Not claimed here.** Anything about economies with infinitely many households.
-/

noncomputable section
open Filter Topology

namespace LargeEconomy

theorem holder_share_falls (α n m : ℝ) (hα1 : α < 1) (hn : 0 < n) (hnm : n < m) :
    α + (1 - α) / m < α + (1 - α) / n := by
  have := div_lt_div_of_pos_left (by linarith : (0 : ℝ) < 1 - α) hn hnm
  linarith

theorem holder_share_limit (α : ℝ) :
    Tendsto (fun n : ℕ => α + (1 - α) / (n : ℝ)) atTop (𝓝 α) := by
  have h : Tendsto (fun n : ℕ => α + (1 - α) / (n : ℝ)) atTop (𝓝 (α + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rwa [add_zero] at h

theorem saver_share_limit (γ lam : ℝ) :
    Tendsto (fun n : ℕ => ((1 + lam * γ) + (1 - lam) * γ / (n : ℝ)) / (1 + γ)) atTop
      (𝓝 ((1 + lam * γ) / (1 + γ))) := by
  have h : Tendsto (fun n : ℕ => (1 + lam * γ) + (1 - lam) * γ / (n : ℝ)) atTop
      (𝓝 ((1 + lam * γ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at h
  exact h.div_const _

theorem floor_limit (γ lam : ℝ) :
    Tendsto (fun n : ℕ => (1 - lam) * γ / (n : ℝ) / (1 + γ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (1 - lam) * γ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 := h.div_const (1 + γ)
  rwa [zero_div] at h2

/-- Concrete witness. Capital share one half. The holder fraction of
consumption falls from three quarters at two households to five eighths at
four households, by `holder_share_falls`. -/
theorem holder_share_falls_witness :
    (1 : ℝ) / 2 + (1 - 1 / 2) / 4 < 1 / 2 + (1 - 1 / 2) / 2 :=
  holder_share_falls (1 / 2) 2 4 (by norm_num) (by norm_num) (by norm_num)

/-- NEGATIVE. Drop the hypothesis `α < 1`. At capital share two the formula
rises with the number of households, so the fall fails. -/
theorem holder_share_falls_NEGATIVE :
    ¬ (2 : ℝ) + (1 - 2) / 4 < 2 + (1 - 2) / 2 := by
  norm_num

/-- Composition with Stage 928. The holder consumption share of
`FactorShares.holder_share`, at the same technology and patience, is
strictly smaller with more households. -/
theorem holder_share_falls_factor_composition (α A b n m : ℝ) (hα : 0 < α)
    (hα1 : α < 1) (hA : 0 < A) (hb : 0 < b) (hb1 : b < 1) (hn : 0 < n)
    (hnm : n < m) :
    ((ProductionHolder.rstar α A b - 1) * ModifiedGoldenRule.kstar α A b +
        WageGrant.wage α A (ModifiedGoldenRule.kstar α A b) / m) /
        (A * ModifiedGoldenRule.kstar α A b ^ α) <
      ((ProductionHolder.rstar α A b - 1) * ModifiedGoldenRule.kstar α A b +
        WageGrant.wage α A (ModifiedGoldenRule.kstar α A b) / n) /
        (A * ModifiedGoldenRule.kstar α A b ^ α) := by
  rw [FactorShares.holder_share α A b m hα hA hb hb1 (hn.trans hnm),
    FactorShares.holder_share α A b n hα hA hb hb1 hn]
  exact holder_share_falls α n m hα1 hn hnm


end LargeEconomy

#print axioms LargeEconomy.holder_share_falls
#print axioms LargeEconomy.holder_share_limit
#print axioms LargeEconomy.saver_share_limit
#print axioms LargeEconomy.floor_limit
#print axioms LargeEconomy.holder_share_falls_witness
#print axioms LargeEconomy.holder_share_falls_NEGATIVE
#print axioms LargeEconomy.holder_share_falls_factor_composition
