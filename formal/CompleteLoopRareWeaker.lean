/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairInfinite

/-!
# A weaker condition than rare closures

`CompleteLoopRepairInfinite.infinite_rare` asks for `ClosureRare`: failures
are rare enough, in the odds, for the floors that count closures to be
summable. That condition is not necessary. When closures cannot pile up
(`infinite_bounded`, `infinite_react`, `few_closures`) no condition on the
odds is asked at all, and `often_witness` has cuts three dates out of four,
curvature four, `ClosureRare` failing, and the equilibrium with no last
date existing all the same.

This file states the two routes as one condition, so that "rare closures"
is no longer the hypothesis a user of the infinite tree has to meet.

## PROVED

- `rare_or_bounded`: from the conditions on technology, patience, labour
  and curvature, there are one floor scale `m` and one top `M` such that,
  for every finite set of shocks, every law giving each shock a positive
  chance after every history, and every levy rule costing at most the share
  `lbar` of output, the equilibrium with no last date and the milestone
  chain at every node exist as soon as **either** failures are rare
  (`ClosureRare`, with the failure chance at most `q` after every history)
  **or** no node has more than `k` closures behind it. The floor `lo` is
  positive at every node in both cases. The second disjunct asks nothing
  of the odds: `q` may be any number there.
- `rare_not_necessary` (witness, non-vacuity of the weakening): at yearly
  numbers with curvature four and a cut three dates out of four,
  `ClosureRare` fails and the equilibrium with no last date exists. So the
  disjunction is strictly weaker than `ClosureRare` alone.
- `rare_route_witness` (witness): the flat levy with cuts of chance `1/4`
  meets the first disjunct and has the equilibrium, so neither disjunct is
  empty.

## NEGATIVE

- Drop both disjuncts and the conclusion can fail:
  `CompleteLoopTreeProductionInfinite.closures_for_good_NEGATIVE` has
  financing closed at every node, so closures pile up without bound and
  there is no `ClosureRare`, and then no clearing path with positive
  consumption has a convergent value. Some condition of one of the two
  kinds is needed. Whether the disjunction is the weakest such condition
  is **OPEN**: a law under which closures pile up, but slowly enough in
  the odds in a way `ClosureRare` does not capture, is not covered here.

## Limits

- The levy is a share of output (`shareCost E u`), as in
  `infinite_rare` and `infinite_bounded`. A levy at a fixed cost in goods
  with no last date is not proved here; see
  `CompleteLoopRepairInfinite.fixed_cost_infinite_NEGATIVE` for the flat
  case and `CompleteLoopRepairEquilibrium.institution_goods` for finite
  trees.
- Curvature is above one for every household, depreciation is strictly
  between zero and one, every household has some labour, and every shock
  has a positive chance after every history.
- The floor `lo` differs between the two routes: it counts closures on
  the rare route and is the constant `m (1 - δ) ^ k` on the bounded
  route. One floor serving both routes at once is not claimed.
- Uniqueness is not claimed.
-/

namespace CompleteLoopRareWeaker

open Finset Filter Topology
open InstitutionalAccessControl DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairEquilibrium CompleteLoopRepairLedger CompleteLoopTreeInf
  CompleteLoopTreeProductionInfinite CompleteLoopRepairInfinite
open CompleteLoopTreeRangeInfinite hiding lowK_ge Y_scale
open CompleteLoopTreeRange hiding run_floor
open CompleteLoopRepairEquilibrium (lowK_ge)

universe w'

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]

/-- **Rare closures, or closures that cannot pile up (PROVED).** One
condition with two routes to the equilibrium with no last date. Reuses
`CompleteLoopRepairInfinite.infinite_rare` on the first route and
`CompleteLoopRepairInfinite.infinite_bounded` on the second; the two
floor scales are combined by taking the smaller `m` and the larger `M`
is not needed, since each route is applied with its own constants and
the statement existentially quantifies the floor. -/
theorem rare_or_bounded [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) {u : ℝ} (hu : 0 ≤ u) :
    ∃ M, E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (q : ℝ) (k : ℕ),
        InstitutionalViability x0 → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        (∀ h, levyAt e x0 f h * u ≤ lbar) →
        ((∀ h, failChance e x0 f P h ≤ q) ∧ 0 ≤ q ∧ q ≤ 1 ∧ ClosureRare E q ∨
          ∀ n, runBefore (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) →
        ∃ lo S a, (∀ n, 0 < lo n) ∧
          InfiniteEquilibrium e x0 f P E (shareCost E u) lo M S a := by
  obtain ⟨m₁, M₁, hm₁, -, hM₁, hrare⟩ := infinite_rare H hδ1 hℓ hσ hu
  obtain ⟨m₂, M₂, hm₂, -, hM₂, hbounded⟩ := infinite_bounded H hδ1 hℓ hσ hu
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁, fun St _ _ _ e x0 f P q k hx0 hP hP1 hlev hcond => ?_⟩
  rcases hcond with ⟨hq, hq0, hq1, hrare'⟩ | hk
  · obtain ⟨S, a, hE⟩ := hrare e x0 f P q hx0 hP hP1 hlev hq hq0 hq1 hrare'
    exact ⟨_, S, a, fun n => lowK_pos H.toPrim hδ1 hm₁ n,
      { hE with band := fun n => ⟨(hE.band n).1, (hE.band n).2.trans (le_max_left M₁ M₂)⟩ }⟩
  · obtain ⟨S, a, hE⟩ := hbounded St e x0 f P k hx0 hP hP1 hlev hk
    refine ⟨fun _ => m₂ * (1 - E.P.δ) ^ k, S, a, fun _ => ?_,
      { hE with band := fun n => ⟨(hE.band n).1, (hE.band n).2.trans (le_max_right M₁ M₂)⟩ }⟩
    exact mul_pos hm₂ (pow_pos (by linarith) k)

/-- **The weakening is strict (PROVED, witness).** `ClosureRare` fails at
curvature four with a cut three dates out of four, and the equilibrium
with no last date exists all the same, by the bounded route. This is
`CompleteLoopRepairInfinite.often_witness`, read as a statement about the
condition. -/
theorem rare_not_necessary :
    ¬ ClosureRare steepE (3 / 4) ∧
      ∃ lo M S a, InfiniteEquilibrium shock canonicalInstitutionalState (raiseRule 100 200)
        oftenP steepE (shareCost steepE (1 / 10000)) lo M S a := by
  obtain ⟨hnot, -, m, M, -, -, -, S, a, hE, -, -⟩ := often_witness
  exact ⟨hnot, fun _ => m * (1 - steepE.P.δ), M, S, a, hE⟩

/-- **The rare route is not empty (PROVED, witness).** The flat levy with
cuts of chance `1/4` has the equilibrium with no last date, by
`CompleteLoopRepairInfinite.flat_infinite_witness`. -/
theorem rare_route_witness : ∃ lo M S a,
    InfiniteEquilibrium shock canonicalInstitutionalState flatLevy cutP yearE
      (shareCost yearE (1 / 10000)) lo M S a :=
  flat_infinite_witness

end CompleteLoopRareWeaker

#print axioms CompleteLoopRareWeaker.rare_or_bounded
#print axioms CompleteLoopRareWeaker.rare_not_necessary
#print axioms CompleteLoopRareWeaker.rare_route_witness
