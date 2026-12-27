# The economy forgets its first capital, when both starts have the same path of compute

Module: `CoreForgetsStart.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Two copies of one economy: the same people, rules, shocks and technology. They differ in first capital only. Do they
come together? Nothing else in the core compares two starts.

## The condition on compute

**Both have the same path of compute** (`Two.path`). That is a condition. Two first capitals give two rents where
compute is short, so two votes on investment, and two paths. It is met where compute is never short and does not wear
out (`two_starts`), along the whole path. People are alike in proportion, and the split is the same at every node.

## PROVED

- `order_kept`: the economy that starts with at least as much capital has at least as much capital, and eats at least as much, at every
  node. Shocks are real, and financing may shut, at most `k` times in a row. The price of an old claim (`CorePriceWhenShut`) carries the
  proof through the closures.
- `one_outcome_with_closures`: so two equilibria of one economy with the same split and the same path of compute are the same, also when
  financing may shut. `CompleteLoopOutcomes.same_compute_same_outcome` asks for financing that is open at every node.
- `gaps_add_up`: real risk, financing open. Under the odds at which claims are priced in the richer economy, the gap in capital summed
  over **all** dates is at most a named number. These are pricing odds and not the true chances.
- `start_forgotten`: a certain future, financing open. The gap in capital goes to zero, and so does the gap in what is eaten: it is at
  most a fixed multiple of the gap in capital (`eat_gap`), and never below zero.
- `two_starts`: such pairs exist, for any two first capitals up to a level that nobody can pass and any split on the ballot.
- `starts_witness` (non-vacuity): yearly numbers, first capitals 32 and 64. With the tight levy and real cuts, with a levy by the toss of
  a coin, and with a certain levy.

## NEGATIVE

- `split_remembered_NEGATIVE`: the split is not forgotten. Two outcomes of one economy from one first capital, with unlike splits held
  for good and a levy that stays above a number, differ in capital by at least `splitGap` after every date. `splitGap` is named in the gap between
  the splits, the levy and the band.
- Who owns is not forgotten either: `CompleteLoopLongShareWorkers.share_not_settled_NEGATIVE` has as many lasting divisions of claims as
  numbers in an interval.

So in the long run the total does not depend on where it started. The rule and the owners do matter.

## A condition used throughout

- Every result that rests on `order_kept` (`one_outcome_with_closures`, `gaps_add_up`, `start_forgotten`) also needs that what a claim
  returns falls fast enough with capital: `Falls` with `e`, and `γ < (α + γ - thi lbar) e`. `twin_falls` checks this at yearly numbers.

## Limits, each OPEN

- Real risk under the true chances. The pricing odds and the true chances can disagree on what happens for sure.
- One outcome when people differ: `CoreOneWhenUnlike` proves two cases, owners with impatient workers, and a certain future in which nobody
  runs out of claims. The rest is open.
- When the vote on new compute has only one answer. It can have two, on two dates (`CoreTwoAnswers`) and with no last date (`CoreTwoAnswersForever`). And two paths of
  compute from two starts.
- The long-run part of a less patient household that works, with real risk.
- `gaps_add_up` and `start_forgotten` with closures. The order holds there, and the sum is not shown.
