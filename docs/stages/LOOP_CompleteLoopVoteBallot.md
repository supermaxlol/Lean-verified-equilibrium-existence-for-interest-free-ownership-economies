# What each household wants from the vote

Module: `CompleteLoopVoteBallot.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- Two questions are voted on at every date, one at a time: how the upkeep
  levy is split between capital income and wages, and how much of the useful
  compute investment is made out of rent. A household ranks options by its
  lifetime wealth at the coming returns and wages.
- `planU_lt_iff`: among options leaving positive wealth, the utility of the
  household's log plan rises exactly with its wealth. `planU_path`: at the
  option in force the plan is the household's plan in the economy.
- `payT_sub`: a household gains from moving the levy to capital income exactly
  when its labour share exceeds its claim share; the date's output is already
  fixed, so the split only moves who pays.
- `payI_le`: the gain from any other investment share is at most its distance
  times the household's marginal gain, counting next date's cleared-market
  income from added capacity.
- `ballot_limit`: the limit of smoothed majority steps is an option that no
  other option beats (`Carries`, Stage 1265's `Beats` for numeric options).

## What is assumed

- Log plans with patience in `(0, 1)`, positive returns, positive wealth at
  the options compared (`planU_lt_iff`); investment shares in `[0, 1]`
  (`payI_le`); for `ballot_limit`, a quota of at least one half and convergent
  weights, margins and smoothed steps.

## What fails

No NEGATIVE in this file.

## Where it stops

- A voter takes the coming returns, wages and votes as given, and counts what
  added capacity does to income at the next date only.
- A voter who also foresaw how the vote moves later prices and later votes is
  a different and harder problem, and is OPEN here.
