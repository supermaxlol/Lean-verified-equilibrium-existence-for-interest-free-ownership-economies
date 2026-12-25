# Votes with CRRA households: an equilibrium exists

Module: `CompleteLoopVoteCRRAExistence.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `path_fixed_limit`: for any sequence of maps of a box of paths into itself,
  each date continuous, finite-horizon fixed points have a limit, and each
  date's equation passes to it. Brouwer at each horizon, then compactness.
  Not tied to votes.
- `vote_equilibrium_exists`: under `CHyp` and any voting rule with continuous
  weights there is a path on which capital is what households supply, capacity
  is what the floor rule and the voted investment build, and at every date no
  split and no investment share beats the one in force (`IsVoteEq5`).

## What is assumed

- `CHyp` for the CRRA vote economy, including a quota of at least one half,
  and voting weights continuous in the claim shares.
- For `path_fixed_limit`: maps of the path box into itself, continuous at
  each date.

## What fails

No NEGATIVE in this file. The low-quota NEGATIVE is in
`CompleteLoopVoteCRRAWitness`.

## Where it stops

- The payoffs are lifetime wealth; that a vote on wealth is a vote on CRRA
  lifetime utility is shown in `CompleteLoopVoteCRRAChain`.
- Voters take the coming returns, wages and votes as given. On investment
  they look one date ahead: added capacity counts through the next date's
  income only. The two questions are voted on one at a time.
- Uniqueness is not claimed.
