# Stage 994: ReachableSplits (possible, reachable and resting ownership splits)

File: [`formal/ReachableSplits.lean`](../../formal/ReachableSplits.lean) (9 audited declarations; imports Mathlib, `TieContinuum`, `ManySaverConverge`, `ManySaverUnequal`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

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

## Backfill audit

Witness: `possible_rest_witness` applies `possible_rest` by name at
`γ = 1`, `λ = 0` with two households and the equal split
`fun _ => 1 / 2`, which is possible since the floor there is `1 / 4`;
some nonnegative saving fractions rest at the equal split.
NEGATIVE: `possible_rest_NEGATIVE` drops the single named hypothesis
`hs` (the split is possible) in the same model; the split `![1, 0]` is
on the simplex but below the floor at household `1`, so it is not
possible and no nonnegative saving fractions rest there.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
