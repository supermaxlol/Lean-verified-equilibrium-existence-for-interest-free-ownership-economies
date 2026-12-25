# Owners who do not work

Module: `CompleteLoopVoteTreeOwners.lean`. Label: **PROVED**, with the limits
below. Author: Shehzad Ahmed.

## What is proved
- `owners_witness`: the yearly economy with two households, one owning all claims
  at the start with no efficiency at work, the other working and starting with
  nothing. On trees of every length there is a vote equilibrium with the chain at
  every node; the owner works zero hours, always consumes, and capital stays above
  one floor.
- `owners_floor`: a floor of the owner's consumption that does not use the length
  of the tree; `owners_floor_witness` applies it to the same yearly economy.
- The capital floor at a closed node uses what a household gets back on its claims
  (`CompleteLoopNodeRange.node_step`), and existence comes from equilibria with a
  small equal part of labour going to zero
  (`CompleteLoopVoteTree.held_equilibrium_exists`).

## What is assumed
- Each household has some labour or starts with some claims (`able`); here the owner
  has claims and no labour.
- `owners_floor` needs `β (1 - δ) ^ (1 - σ) < 1`, so that consuming a fixed part of
  the claims at each date is worth a finite amount, and positive starting claims.

## What fails
- `no_means_NEGATIVE`: drop `able`, and a household with neither labour nor claims
  cannot consume, so there is no vote equilibrium.

## Where it stops
- `owners_floor` uses the worst return, `1 - δ` at every date, so its condition is
  stronger than it has to be; at patience `0.96` or `0.94`, depreciation `0.08` and
  curvature two it fails. Without a condition of this kind a floor that ignores the
  length is **OPEN** here.
- The tree is finite. The floor in `CompleteLoopVoteTree.mix_floor` needs no such
  condition and uses the tree.
