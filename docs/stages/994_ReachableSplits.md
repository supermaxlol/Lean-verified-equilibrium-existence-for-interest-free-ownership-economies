# Stage 994: ReachableSplits (possible, reachable and resting ownership splits)

File: [`formal/ReachableSplits.lean`](../../formal/ReachableSplits.lean) (7 audited declarations; imports Mathlib, `TieContinuum`, `ManySaverConverge`, `ManySaverUnequal`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx). Label: **PROVED** for the claims above.

Three sets of ownership splits are easy to confuse. A split is *possible* if it lies on the
simplex and gives every household at least the floor `f = (1 - λ)γ/n/(1 + γ)`. It is *reachable
in one step* if some saving fractions take some split there in one date. It is a *resting* split
if some saving fractions keep it where it is. With fixed positive fractions, the split that a path
*reaches in the long run* is a fourth object.

Assume `γ ≥ 0`, `0 ≤ λ ≤ 1` (strict where stated).

* `issue_possible`: issuance applied to any distribution gives a possible split.
* `possible_issue`: every possible split is issuance applied to some distribution.
* `one_step_possible`: every split reached in one step, from any start and with any
  nonnegative saving fractions, is possible.
* `rest_possible`: every resting split is possible.
* `possible_rest`: with `γ > 0` and `λ < 1`, every possible split is a resting split for some
  nonnegative saving fractions (from Stage 930).
* `possible_not_single`: with two or more households there is more than one possible split.
* `reached_uniform_iff`: with fixed positive fractions, the split that every path reaches
  (Stage 988) is the equal split exactly when all households save the same fraction.

So possible splits, splits reachable in one step and resting splits are the same set: the
simplex above the floor. The model does not pin down one of them until saving fractions are
fixed. Once they are fixed and positive, exactly one split is reached from every start
(Stage 988), and it is the equal split only when all households save alike.

## Not claimed

Which possible split is best by any welfare criterion. Saving fractions derived from one price
path for all starting splits.

## Builds on

Stages 930 (`TieContinuum`), 988 (`ManySaverConverge`) and 971 (`ManySaverUnequal`), all
imported.
