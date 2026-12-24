# One outcome or many

Module: `CompleteLoopOneOutcome.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The complete loop with no last date has a vote equilibrium
(`CompleteLoopVoteTreeCut.vote_equilibrium_no_last_date`). Is it the only one? Here
are an exact case with a continuum of them, and an exact case with one.

Both are about households that are alike: the same patience, curvature, labour and
first claims. They then carry the same claims (`alike_same`).

## Many

- PROVED `several_outcomes`: let every household have some labour, or be impatient enough
  (`β (1 - δ) ^ (1 - σ) < 1`). With the split of the levy on the ballot, there is a vote
  equilibrium for every split on the ballot, with that split at every node. Each
  household holds the same part of claims as of labour, so no split moves what it
  owes, and nobody gains from another one.
- PROVED `every_split_one_floor`: when compute is plentiful and does not wear out, one
  floor on capacity serves every split, so all these outcomes are outcomes of one
  economy with the same givens (`floor_free`).
- PROVED `outcomes_differ`: on a line of dates with open financing and a levy, two of
  them with different splits do not have the same claims and capacity. The split
  changes the return on saving.
- PROVED `many_witness`: one yearly economy with two households that are alike, and one
  floor on capacity. There are as many outcomes as numbers between zero and one.
  Their capacity is the same and their claims differ.

## One

- PROVED `one_outcome`: on any tree of shocks and closures, let compute never be short,
  and fix the split where the levy takes the same part of capital's income and of
  labour's (or let there be no levy). Then any two vote equilibria have the same
  claims, capital, capacity and consumption at every node. The vote on investment
  may differ in name only: there is no rent to invest.
- PROVED `good_of_vote`: compute is never short in any vote equilibrium when capacity
  does not wear out and the first capacity covers the demand at a level of capital
  that nobody can pass.
- PROVED `one_witness`: a yearly economy with real shocks, the tight levy and plenty of
  compute has a vote equilibrium, and every other one is the same.

## Leaving

- PROVED `group_exit_witness`: the numbers for `CompleteLoopGroupExit.group_exit`. In that
  yearly economy one of the two households takes out half of all claims at any node.

## What this says

The ballot on the split is where the choice between outcomes lies. When people are
alike it is not decided by their votes, though it matters to all of them.

## Limits

- Whether the outcome is unique is **OPEN** when households differ, and when compute is
  short. Its rent is paid to claims, so the return is not output at the margin.
- `good_of_vote`, `every_split_one_floor` and both witnesses need compute that never wears
  out, and plenty of it. When compute wears out or is short, `several_outcomes` still
  gives an outcome for every split, but the floor on capacity may differ from split
  to split.
- "Exactly one" is for one given floor on capacity and a split that is fixed and not
  voted on. It is about claims, capital, capacity and consumption. The voted share of
  investment is not covered: with no rent, every share invests nothing.
- The continuum comes from households that are exactly alike.
