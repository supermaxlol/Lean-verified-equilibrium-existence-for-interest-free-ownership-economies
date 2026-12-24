# What the votes do

Module: `CompleteLoopVoteEffects.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- These results hold on every vote equilibrium, not only on the one that `vote_equilibrium_exists`
  gives.
- `split_bottom`, `split_top`: the split goes as far towards wages as the menu allows when those
  whose claim share exceeds their labour share are decisive, and as far towards capital income when
  the others are.
- `owners_keep_scarce`: when households that live from claims alone are decisive, investment never
  brings capacity up to next date's demand; they would lose the rent, and the compute rent stays
  positive.
- `workers_build_full`: when households whose gain in wages outweighs their loss of rent are
  decisive, all useful investment is made. `full_meets_demand`: if the full investment is made and
  the rent can pay for the gap, next date's capacity equals demand and the rent is zero.
- `levy_moves_to_capital`: with one working household, the most patient, votes by claim share move
  the levy to capital income in finite time and keep it there — unlike Stages 882 and 891, where a
  share-weighted vote never changes its rule.

## What is assumed

- `VHyp` and a vote equilibrium `IsVoteEq`; a decisive coalition under the rule for the split and
  investment results, with useful investment positive for `owners_keep_scarce` and
  `workers_build_full`.
- For `levy_moves_to_capital`: the majority rule, one household with all the labour and strictly the
  most patient, at least one other household, and positive upkeep at every date.

## What fails

No NEGATIVE in this file.

## Where it stops

- Each result is conditional on who is decisive (and, for `levy_moves_to_capital`, on the single
  most-patient worker); no outcome is claimed for other coalitions or rules.