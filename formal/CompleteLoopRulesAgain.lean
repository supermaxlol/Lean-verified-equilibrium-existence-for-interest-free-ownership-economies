/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRulePath

/-!
# Voting on the rules again at each date, and the condition on tastes

Two remainders, stated exactly, building on what is already proved and
reproving none of it.

## Voting on the rules again at each date

Already proved: people choose the rules once, before the first date
(`CompleteLoopConstitution.charter_stands`,
`CompleteLoopConstitution.charter_keeps_itself`,
`CompleteLoopRulePath.plan_stands`, `one_change_stands`), and a plan may
name different terms after each history (`CompleteLoopRulePath.mix_allowed`,
`plan_outcomes`). Also already proved, as a NEGATIVE:
`CompleteLoopRulePath.date_by_date_NEGATIVE` — if people instead vote at
each node on the terms there, with the choice at other nodes given, then
with two nodes and two sets of terms every pair of choices is changed at
one of the nodes, by everybody, under every quota below one. The worths
there are given numbers; whether the core itself brings such worths is
OPEN.

The missing remainder is the positive side of voting again: when does a
vote held again at each date have a choice that stands at that date?
This file proves it under the same quota condition as the vote held
once, provided the worths at a date do not depend on the choices made at
other dates. That proviso is exactly what the NEGATIVE shows cannot be
dropped.

## PROVED

- `every_date_some_stands`: finitely many sets of terms, the same vote
  weights under each, each quota at least `1 - 1 / m` for `m` sets of
  terms, and at each date a worth for each set of terms and each
  household. Then at every date some set of terms is beaten by no other
  under its own rule at that date. The set of terms that stands may
  differ from date to date; that one set stands at all dates at once is
  not claimed, and is false in general when worths move.
- `two_terms_every_date` (witness, non-vacuity): with two sets of terms a
  quota of one half is enough at every date, for any worths at each date.
- `date_by_date_dependence_NEGATIVE`: the dependence proviso cannot be
  dropped. This is `CompleteLoopRulePath.date_by_date_NEGATIVE`, restated
  as the NEGATIVE for `every_date_some_stands`: worths that depend on the
  choice at the other node can leave every pair of choices beaten at one
  of the nodes, under every quota below one.

## The condition on tastes

Already proved: the vote economy asks curvature above one
(`CompleteLoopVoteTreeRange.Base.σ_gt_one`), while the single chain and
the hours economy ask only curvature positive and not one
(`CompleteLoopHours.HRange.σ_pos`, `σ_ne_one`;
`CompleteLoopCRRAGeneric`), and marginal utility supports consumption
for every curvature positive and not one
(`CrraGeneralSigma.crra_supergradient_general`), with support extending
to zero consumption exactly when curvature is below one
(`CrraGeneralSigma.crra_supergradient_nonneg_domain`,
`sigma_gt_one_fails_at_zero_NEGATIVE`).

The missing remainder is whether the vote itself, and not only the
saving plan, stands at curvature at or below one. That is **OPEN** here,
for a named reason: the gain argument on the tree
(`CompleteLoopVoteTreeCut.gain_pos_inf`) and the floor of consumption
behind it use curvature above one, and no file in the base derives a
consumption floor at curvature below one on the infinite tree
(`CompleteLoopTreeProductionInfinite` names this gap). What this file
adds is the exact boundary of the taste condition that the supporting
argument needs, so that the open part is not confused with it:

- `taste_support_boundary`: for curvature in `(0, 1)` marginal utility
  supports consumption on the whole nonnegative half-line, and for
  curvature above one it does not: at curvature two support at
  consumption one fails at zero. So curvature above one is not needed
  for support; it is needed, in the present base, for the floor.

## Limits

- In `every_date_some_stands` the worths at each date are given numbers,
  as in `CompleteLoopConstitution.some_stands`, which this file applies
  date by date. That the core brings worths independent of other dates'
  choices is not proved and, by the NEGATIVE, cannot be assumed.
- The weights are the same under every set of terms, as in
  `charter_keeps_itself`. Different weights are covered for the vote held
  once by `charter_stands` with a first constitution; the same with
  voting again is not claimed here.
- To stand is not to win, and nobody is claimed to keep the same terms
  when a later date comes beyond the date-by-date statement above.
-/

namespace CompleteLoopRulesAgain

open Finset
open CompleteLoopConstitution (BeatsBy some_stands)
open VotingRulesOnMenu (VotingRule)

variable {I M D : Type*} [Fintype I] [DecidableEq I] [Fintype M] [Nonempty M]

/-- **Voting again at each date: some terms stand at every date
(PROVED).** Reuses `CompleteLoopConstitution.some_stands` at each date.
The worths `v d` at date `d` are given and do not depend on the choices
at other dates; `date_by_date_dependence_NEGATIVE` shows that proviso
cannot be dropped. -/
theorem every_date_some_stands {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {R : M → VotingRule I}
    (hR : ∀ m m', (R m).weights x = (R m').weights x)
    (hq : ∀ m, 1 - 1 / (Fintype.card M : ℝ) ≤ (R m).quota) (v : D → M → I → ℝ) :
    ∀ d, ∃ m, ∀ m', ¬ BeatsBy (R m) x (v d) m' m :=
  fun d => some_stands hx hR hq (v d)

/-- **Witness: two sets of terms, quota one half, every date (PROVED).**
Non-vacuity of `every_date_some_stands` at the smallest menu. -/
theorem two_terms_every_date {x : I → ℝ} (hx : ∀ i, 0 ≤ x i) {R : Fin 2 → VotingRule I}
    (hR : ∀ m m', (R m).weights x = (R m').weights x)
    (hq : ∀ m, 1 / 2 ≤ (R m).quota) (v : D → Fin 2 → I → ℝ) :
    ∀ d, ∃ m, ∀ m', ¬ BeatsBy (R m) x (v d) m' m := by
  refine every_date_some_stands hx hR (fun m => ?_) v
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
  rw [hcard]
  have := hq m
  norm_num at this ⊢
  linarith

/-- **NEGATIVE: drop the independence of worths from other dates'
choices.** With worths depending on the choice at the other node, every
pair of choices is beaten at one of the nodes, by everybody, under every
quota below one. This is `CompleteLoopRulePath.date_by_date_NEGATIVE`;
whether the core itself brings such worths is OPEN. -/
theorem date_by_date_dependence_NEGATIVE :
    ∃ v : Bool → (Bool → Bool) → ℝ, ∀ c : Bool → Bool, ∃ n : Bool,
      ∀ {I : Type} [Fintype I] [DecidableEq I] (R : VotingRule I) (x : I → ℝ),
        R.quota < 1 → 0 < ∑ i, R.weights x i →
        BeatsBy R x (fun m (_ : I) => v n (Function.update c n m)) (!(c n)) (c n) :=
  CompleteLoopRulePath.date_by_date_NEGATIVE

/-- **The exact boundary of the taste condition for support (PROVED).**
Below curvature one, marginal utility supports consumption on the whole
nonnegative half-line (`CrraGeneralSigma.crra_supergradient_nonneg_domain`);
above one it does not (`CrraGeneralSigma.sigma_gt_one_fails_at_zero_NEGATIVE`
at curvature two). Curvature above one in the vote economy is therefore
a condition for the consumption floor in the present base, not for
support. The vote at curvature at or below one is OPEN, for the reason
named in the header. -/
theorem taste_support_boundary :
    (∀ σ : ℝ, 0 < σ → σ < 1 → ∀ c : ℝ, 0 < c → ∀ x : ℝ, 0 ≤ x →
      CrraGeneralSigma.crraUtility σ x
        ≤ CrraGeneralSigma.crraUtility σ c + c ^ (-σ) * (x - c)) ∧
    ¬ ∀ x : ℝ, 0 ≤ x →
      CrraGeneralSigma.crraUtility 2 x
        ≤ CrraGeneralSigma.crraUtility 2 1 + (1 : ℝ) ^ (-2 : ℝ) * (x - 1) :=
  ⟨fun σ hσ hσ1 c hc => CrraGeneralSigma.crra_supergradient_nonneg_domain hσ hσ1 hc,
    CrraGeneralSigma.sigma_gt_one_fails_at_zero_NEGATIVE⟩

end CompleteLoopRulesAgain

#print axioms CompleteLoopRulesAgain.every_date_some_stands
#print axioms CompleteLoopRulesAgain.two_terms_every_date
#print axioms CompleteLoopRulesAgain.date_by_date_dependence_NEGATIVE
#print axioms CompleteLoopRulesAgain.taste_support_boundary
