# One outcome or many

Module: `CompleteLoopOneOutcome.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The complete loop with no last date has a vote equilibrium
(`CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date`). Is it the only one? Here
are an exact case with a continuum of them, and an exact case with one.

Both are about households in proportion (`InProportion`): the same patience and the same
curvature, and each starts with the same part of all claims as of all labour. They
may be of any sizes. Each then holds that part at every node (`alike_share`).
Households that are alike are one case (`Alike.inProportion`, `alike_same`).

## Many

- PROVED `several_outcomes`: under `VoteBase` and `InfOK`, let every household have some
  labour, or be impatient enough (`β (1 - δ) ^ (1 - σ) < 1`). For every split in
  `[tlo, thi]` there is a vote equilibrium with that split at every node. Each
  household holds the same part of claims as of labour, so no split moves what it
  owes, and nobody gains from another one.
- PROVED `every_split_one_floor`: when compute is plentiful and does not wear out, one
  floor on capacity serves every split, so all these outcomes are outcomes of one
  economy with the same givens (`floor_free`).
- PROVED `lower_incomes`: a change in incomes is carried only if those whose income rises
  somewhere are decisive.
- PROVED `outcomes_differ`: on a line of dates with open financing and a levy, two of
  them with different splits do not have the same claims and capacity. The split
  changes the return on saving.
- PROVED `many_witness`: one yearly economy on a line of dates, with two households that
  are alike, a levy of 1% at every date, compute that does not wear out, and one floor
  on capacity. For every split from none to all there is an outcome with that split at
  every date. Their capacity is the same and their claims differ. No movement of the
  split over time is shown.

## One

- PROVED `one_outcome`: under `VoteBase` and `InfOK`, with households in proportion,
  technology meeting `Tangent`, the split fixed (`tlo = thi`) where the levy takes the
  same part of capital's income and of labour's at every node with a levy, and the
  levy at most `α + ω`, take two `Good` equilibria at the same floor on capacity:
  vote equilibria with capital and capacity above zero, the floor condition, and
  compute never short. Then they have the same claims, capital, capacity and
  consumption at every node. The voted share of investment is not covered.
- PROVED `good_of_vote`: compute is never short in any vote equilibrium when capacity
  does not wear out and the first capacity covers the demand at a level of capital
  that nobody can pass.
- PROVED `one_witness`: a yearly economy with real shocks, the tight levy and plenty of
  compute has a vote equilibrium, and every other one is the same.

## Leaving

- PROVED `group_exit_witness`: the numbers for `CompleteLoopGroupExit.group_exit`. In that
  yearly economy one of the two households takes out half of all claims at any node.

## What this says

The ballot on the split is where the choice between outcomes lies. When people are in
proportion it is not decided by their votes, though it matters to all of them.

## Limits

- Here the outcome is unique only when households are in proportion and compute is
  plentiful. When compute is short its rent is paid to claims, so the return is not
  output at the margin.
  `CompleteLoopOutcomes` has what holds when people differ and when compute is short.
- `good_of_vote`, `every_split_one_floor` and both witnesses need compute that never wears
  out, and plenty of it. When compute wears out or is short, `several_outcomes` still
  gives an outcome for every split, but the floor on capacity may differ from split
  to split.
- "Exactly one" is for one given floor on capacity, a split fixed as above, and
  `Good` equilibria. It is about claims, capital, capacity and consumption. The voted
  share of investment is not covered: with no rent, every share invests nothing.
- The continuum comes from households whose claims are exactly in proportion to their
  labour.
