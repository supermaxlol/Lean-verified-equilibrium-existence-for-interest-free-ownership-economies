# A challenge to the levy rule, when voters see the whole economy

Module: `CompleteLoopAmendValue.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

## What is proved

- `best_loss_le`: a best plan loses no more than living from income alone, and that bound does not grow with the
  length of the tree. `level_sum` and `later_sum`: chances at each date add up to one.
- `noLevy_loss_ge`: without the levy capital wears out, and everybody's loss grows by a fixed amount a date when
  patience is high enough against wear.
- `levy_worth_more`: so from some length on every household, rich or poor, is worth strictly more with the levy,
  in every equilibrium in the band under the one rule and every equilibrium under the other.
- `ending_never_carries`: then no decisive coalition prefers to end the levy.
- `unanimous_vote`: in every stationary voting equilibrium of Stage 1287 over the two economies, the levy is
  never given up; if the other rule may be proposed, it is brought back at once after it was given up.
- `levy_seen_witness`: yearly numbers with curvature four; both economies have equilibria, the household
  starting with no claims gains too, and the voting equilibrium exists.

## What is assumed

- Voters compare whole economies under two rules: the levy in force, and no levy from the first date on, each
  with its own equilibrium.
- Every household has some labour, curvature is above one, and patience is high enough against wear (`1 ≤ D.P.β
  j * ((1 - D.P.δ) ^ θ) ^ (1 - D.σ j)`).
- The starting budget is below two administrations and the levy never exceeds `lbar` of output.

## What fails

- `one_date_NEGATIVE`: on a tree of one date everybody who owes part of the levy is worth more without it, so
  the length cannot be dropped.
- `closed_agenda_NEGATIVE`: if nobody may propose the levy again once it has ended, the economy stays without it
  for ever, although everybody would change it. The right to challenge is needed.

## Where it stops

- The comparison ends the levy at the first date; a motion late in the tree is not covered, and near the last
  date it carries, by `last_levy_falls`.
- `unanimous_vote` is a vote between two standing economies, with voting weights at the first claims; it is not
  a vote inside one tree.
- One rule is always no levy at all; two rules that both keep the limits are not compared, and three rules may
  cycle (`AmendmentCycles`).
- The length `N` exists but is not computed. The tree is finite, patience is the same in every vote, and the
  witness is not fitted to data.
