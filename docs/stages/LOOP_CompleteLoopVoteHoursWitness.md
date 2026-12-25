# Two ballots when households choose their hours

Module: `CompleteLoopVoteHoursWitness.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved
- `votes_change_hours_economy`: an equilibrium exists under each ballot, with the
  milestone chain, a labour market that clears at chosen hours at every date, and no
  better plan of consumption, hours and claims.
- On every equilibrium, votes by claims put all of the date-0 upkeep on wages, while
  one household one vote puts all of it on capital income.
- Pay net of the cost of work, after the levy, at date 0 is 42 under votes by claims
  and 48 under one household one vote; what the owner owes at date 0 is 0 and `10/3`.
- Each worker's hours squared at date 0 is 240 under both ballots, and compute at
  date 1 is below demand with positive rent under votes by claims, and equal to
  demand with no rent under one household one vote.

## What is assumed
- Three households with curvature `2` and patience `1/128`; half of capital wears
  out each date.
- One owner holds `5/9` of the claims and cannot work; two workers hold `2/9` each
  and choose their hours.
- Upkeep takes `1/40` of output, and only the ballot differs between the two cases.
- Labour's part of the levy is a head charge, so hours at date 0 are the same.

## What fails
- No NEGATIVE in this file.

## Where it stops
- This is one set of numbers, not a general claim about which ballot does what.
- The comparison is between these two ballots in this economy; nothing here says
  hours respond to the levy or its split.
