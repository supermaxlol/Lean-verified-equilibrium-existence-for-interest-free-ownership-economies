/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRulePath

/-!
# The exact conditions on tastes, and where they bind

Reconciliation at main `49bf9c62`. The conditions on tastes are not one
condition; they differ by part of the core, and this file states the
boundary exactly, reusing the proved support results and reproving none
of them.

Already proved on main:

- The vote economy asks curvature above one for every household
  (`CompleteLoopVoteTreeRange.Base.σ_gt_one`).
- The single chain and the hours economy ask only curvature positive
  and not one (`CompleteLoopHours.HRange.σ_pos`, `σ_ne_one`;
  `CompleteLoopCRRAGeneric`).
- Marginal utility supports consumption at every positive consumption
  for every curvature positive and not one
  (`CrraGeneralSigma.crra_supergradient_general`), and the support
  extends to zero consumption when curvature is below one
  (`CrraGeneralSigma.crra_supergradient_nonneg_domain`).
- The log case, curvature exactly one, is excluded from that formula
  and is the separate limit of Stage 1683.

## PROVED here

- `taste_support_boundary`: for curvature in `(0, 1)` marginal utility
  supports consumption on the whole nonnegative half-line, while at
  curvature two support at consumption one already fails at zero
  consumption. So curvature above one is not needed for support; in
  the present base it is needed for the consumption floor behind the
  vote's gain argument.
- `taste_support_positive`: for every curvature positive and not one,
  support holds at every positive consumption, with positive marginal
  utility. The taste condition for support alone is therefore
  `0 < σ`, `σ ≠ 1`, strictly weaker than the vote economy's `1 < σ`.
- `taste_witness_below_one` (witness, non-vacuity): curvature one half
  meets the weaker condition and has support down to zero consumption,
  so the weakening is not empty.

## NEGATIVE

- `taste_support_at_zero_NEGATIVE`: drop `σ < 1` and support at zero
  consumption can fail, at curvature two. This is
  `CrraGeneralSigma.sigma_gt_one_fails_at_zero_NEGATIVE`.

## OPEN, named

Whether the vote itself, and not only the saving plan, stands at
curvature at or below one is **OPEN**. The gain argument on the tree
(`CompleteLoopVoteTreeCut.gain_pos_inf`) and the floor of consumption
behind it use curvature above one, and no file in the base derives a
consumption floor at curvature below one on the infinite tree
(`CompleteLoopTreeProductionInfinite` names this gap). This file does
not claim the vote at `σ ≤ 1`; it separates the support condition,
which is settled, from the floor condition, which is not.

## Limits

- Support is a statement about one household's utility at one date.
  It is not an equilibrium, and no equilibrium at curvature at or
  below one is claimed here.
- The response of hours to pay is still common to all households and
  wealth still does not move hours, as in `CompleteLoopHours`.
-/

namespace CompleteLoopTasteConditions

/-- **Support needs only positive curvature, not curvature above one
(PROVED).** Reuses `CrraGeneralSigma.crra_supergradient_general`. -/
theorem taste_support_positive {σ c : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1)
    (hc : 0 < c) :
    0 < c ^ (-σ) ∧ ∀ x : ℝ, 0 < x →
      CrraGeneralSigma.crraUtility σ x
        ≤ CrraGeneralSigma.crraUtility σ c + c ^ (-σ) * (x - c) :=
  CrraGeneralSigma.crra_supergradient_general hσ hσ1 hc

/-- **The exact boundary of the taste condition for support (PROVED).**
Below curvature one, marginal utility supports consumption on the
whole nonnegative half-line
(`CrraGeneralSigma.crra_supergradient_nonneg_domain`); above one it
does not (`CrraGeneralSigma.sigma_gt_one_fails_at_zero_NEGATIVE` at
curvature two). Curvature above one in the vote economy is therefore
a condition for the consumption floor in the present base, not for
support. The vote at curvature at or below one is OPEN, for the
reason named in the header. -/
theorem taste_support_boundary :
    (∀ σ : ℝ, 0 < σ → σ < 1 → ∀ c : ℝ, 0 < c → ∀ x : ℝ, 0 ≤ x →
      CrraGeneralSigma.crraUtility σ x
        ≤ CrraGeneralSigma.crraUtility σ c + c ^ (-σ) * (x - c)) ∧
    ¬ ∀ x : ℝ, 0 ≤ x →
      CrraGeneralSigma.crraUtility 2 x
        ≤ CrraGeneralSigma.crraUtility 2 1 + (1 : ℝ) ^ (-2 : ℝ) * (x - 1) :=
  ⟨fun σ hσ hσ1 c hc => CrraGeneralSigma.crra_supergradient_nonneg_domain hσ hσ1 hc,
    CrraGeneralSigma.sigma_gt_one_fails_at_zero_NEGATIVE⟩

/-- **Witness: curvature one half (PROVED, non-vacuity).** It meets
the weaker taste condition `0 < σ`, `σ ≠ 1`, fails the vote economy's
`1 < σ`, and marginal utility at consumption one supports every
nonnegative consumption. -/
theorem taste_witness_below_one :
    (0 : ℝ) < 1 / 2 ∧ ¬ (1 : ℝ) < 1 / 2 ∧ ∀ x : ℝ, 0 ≤ x →
      CrraGeneralSigma.crraUtility (1 / 2) x
        ≤ CrraGeneralSigma.crraUtility (1 / 2) 1
          + (1 : ℝ) ^ (-(1 / 2) : ℝ) * (x - 1) :=
  ⟨by norm_num, by norm_num,
    CrraGeneralSigma.crra_supergradient_nonneg_domain (by norm_num)
      (by norm_num) one_pos⟩

/-- **NEGATIVE: drop `σ < 1`.** Support at zero consumption fails at
curvature two, so the boundary in `taste_support_boundary` cannot be
moved to all positive curvature. -/
theorem taste_support_at_zero_NEGATIVE :
    ¬ ∀ x : ℝ, 0 ≤ x →
      CrraGeneralSigma.crraUtility 2 x
        ≤ CrraGeneralSigma.crraUtility 2 1 + (1 : ℝ) ^ (-2 : ℝ) * (x - 1) :=
  CrraGeneralSigma.sigma_gt_one_fails_at_zero_NEGATIVE

end CompleteLoopTasteConditions

#print axioms CompleteLoopTasteConditions.taste_support_positive
#print axioms CompleteLoopTasteConditions.taste_support_boundary
#print axioms CompleteLoopTasteConditions.taste_witness_below_one
#print axioms CompleteLoopTasteConditions.taste_support_at_zero_NEGATIVE
