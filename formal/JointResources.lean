/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import LabourCapitalCRS

/-!
# Where output goes in the economy with chosen labour (Stage 975)

**Status: PROVED.**

Capital per unit of labour `k > 0`, total labour `L > 0`, worker labour `L_w`. The holder earns
the net return `ρ = (R(k) - 1) k` per unit of labour on capital `kL`, plus the wage on its own
hours `L - L_w`. Workers earn the wage on `L_w`.

* `resources`: holder consumption `ρL + w(L - L_w)`, worker consumption `w L_w` and replacement
  of worn capital `δ k L` add up exactly to output `A (kL)^α L^(1-α)`.
* `holder_cons_pos`: if the holder's hours are non-negative and `ρ > 0`, its consumption is
  positive.

So the joint stationary state of Stage 966 uses all output and no more: nothing is created or
lost between production, wear, and the two kinds of household.

**Not claimed here.** That consumption equals income out of steady state.
-/

noncomputable section

namespace JointResources
open ModifiedGoldenRule WageGrant DepreciationGolden LabourCapitalCRS

theorem resources (α A δ k L Lw : ℝ) (hk : 0 < k) (hL : 0 < L) :
    ((rgross α A δ k - 1) * k * L + wage α A k * (L - Lw)) + wage α A k * Lw +
      δ * (k * L) = out α A (k * L) L := by
  rw [exhaust α A k L hk hL]
  unfold rgross
  ring

theorem holder_cons_pos (α A δ k L Lw : ℝ) (hα1 : α < 1) (hA : 0 < A) (hk : 0 < k)
    (hL : 0 < L) (hρ : 0 < (rgross α A δ k - 1) * k) (hh : Lw ≤ L) :
    0 < (rgross α A δ k - 1) * k * L + wage α A k * (L - Lw) := by
  have hw := wage_pos α A k hα1 hA hk
  have h1 := mul_pos hρ hL
  have h2 := mul_nonneg hw.le (sub_nonneg.2 hh)
  linarith

/-- Concrete witness. At `α = 1 / 2`, `A = 2`, `δ = 0`, `k = 1`, `L = 1`
and `Lw = 0`, holder consumption, worker consumption and replacement of
worn capital add up exactly to output, by `resources`. -/
theorem resources_witness :
    ((rgross (1 / 2) 2 0 1 - 1) * 1 * 1 + wage (1 / 2) 2 1 * (1 - 0)) +
        wage (1 / 2) 2 1 * 0 + 0 * (1 * 1) =
      out (1 / 2) 2 (1 * 1) 1 :=
  resources (1 / 2) 2 0 1 1 0 (by norm_num) (by norm_num)

/-- NEGATIVE. Drop the named hypothesis `hh` (`Lw ≤ L`) in
`holder_cons_pos`. At the same `α = 1 / 2`, `A = 2`, `δ = 0`, `k = 1`
and `L = 1`, but with `Lw = 3`, the holder's consumption expression is
`-1`, so its positivity fails; the other hypotheses of
`holder_cons_pos` still hold at these parameters. -/
theorem holder_cons_pos_NEGATIVE :
    ¬ ∀ α A δ k L Lw : ℝ, α < 1 → 0 < A → 0 < k → 0 < L →
      0 < (rgross α A δ k - 1) * k →
      0 < (rgross α A δ k - 1) * k * L + wage α A k * (L - Lw) := by
  intro h
  have h1 := h (1 / 2) 2 0 1 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [DepreciationGolden.rgross, ModifiedGoldenRule.mpk])
  norm_num [DepreciationGolden.rgross, ModifiedGoldenRule.mpk, WageGrant.wage] at h1

end JointResources

#print axioms JointResources.resources
#print axioms JointResources.holder_cons_pos
#print axioms JointResources.resources_witness
#print axioms JointResources.holder_cons_pos_NEGATIVE
