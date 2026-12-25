# An equilibrium in which votes set the levy split and compute investment

Module: `CompleteLoopVoteExistence.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `vote_equilibrium_exists`: for any households with log utility, any
  patience, claims and labour that meet `VHyp`, any upkeep path that both
  sides can pay, and any voting rule with continuous weights and a quota of
  at least one half (one share one vote and one household one vote are both
  cases), there is a path on which the capital income share is the one the
  economy produces, rent invested is the voted share of the most useful
  investment, and at every date no split and no investment share beats the
  one in force. The outcome of every vote depends on who owns what, and who
  owns what depends on the whole path; this file closes that circle.
- `finite_fixed_point` is the finite-horizon step: each vote is replaced by a
  smoothed majority step and Brouwer (`FixedPointToolkit.brouwer_interface`)
  gives a fixed point; as the horizon grows and the smoothing sharpens, the
  limit is unbeaten at every date by `ballot_limit`.

## What is assumed

- `VHyp` (including full capital depreciation and a quota of at least one
  half, as in `CompleteLoopVoteEconomy`) and voting weights continuous in the
  claim shares.

## What fails

No NEGATIVE in this file.

## Where it stops

- Voters take the coming returns, wages and votes as given. On investment
  they look one date ahead: added capacity counts through the next date's
  income only. The two questions are voted on one at a time.
- Utility is logarithmic and capital depreciates fully; the CRRA version is
  `CompleteLoopVoteCRRAExistence`.
