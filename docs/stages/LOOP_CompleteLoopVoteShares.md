# Wealth and claim shares for any path of the capital income share

Module: `CompleteLoopVoteShares.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `sh_pos`, `sh_sum`, `sh_succ`, `ratio_rec`: wealth shares are positive, add to
  one, move by patience, and the ratio of resources to wealth follows its recursion.
- `claimShare_sum`, `claimShare_zero`: claim shares add to one and start at the
  given shares.
- `yT_bounds`: bounds on capital income over wealth, from the bounds on the path
  `a` and on patience only.
- `claimShare_nonneg`: when labour sits with the most patient households and they
  start with enough claims, no household ever borrows, whatever the path `a`
  between its bounds.
- `surrogate_aS`: the definitions match those of `CompleteLoopSavingWorkers` at a
  surrogate economy whose capital exponent and levy path reproduce `a` exactly.

## What is assumed
- `AHyp`: regular primitives, `P.δ = 1`, patience below one, labour shares
  nonnegative and adding to one.
- The path `a` of capital income as a share of the resources left to households
  stays between two bounds `alo` and `ahi` inside `(0,1)`.
- For `claimShare_nonneg`, labour sits with the most patient households
  (`PatientLabour`) and the starting claims satisfy the stated lower bound.

## What fails
- No NEGATIVE in this file.

## Where it stops
- Nothing is derived again: every property is read off from
  `CompleteLoopSavingWorkers` through the surrogate economy.
- The closed form is for a path `a` between its bounds; where that path comes from
  (votes, rent invested) is not settled here.
