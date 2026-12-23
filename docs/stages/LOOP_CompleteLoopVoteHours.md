# Votes when households choose their hours

Files: `formal/CompleteLoopVoteHours.lean`, `formal/CompleteLoopVoteHoursWitness.lean`.
Builds on `CompleteLoopVoteCRRAChain` and `CompleteLoopHoursMarket`.

## What is proved

- `hoursMkt_reg` (**PROVED**): production at chosen hours meets the
  conditions the votes ask of a production side.
- `hours_out`, `hours_rent`, `hours_income` (**PROVED**): its output, its
  compute rent and labour's pay net of the cost of work are those of the
  cleared labour market.
- `hours_own` (**PROVED**): owners gain less than compute costs once demand
  is met. This is what `owners_keep_scarce5` asks of production, and with
  chosen hours it always holds.
- `hours_votes_exist` (**PROVED**): a vote equilibrium exists. At every date
  the milestone chain closes, hours are each household's one best choice,
  labour clears at one level, and goods balance. No plan of consumption,
  hours and claims does better, up to a tail that vanishes.
- `votes_change_hours_economy` (**PROVED**, non-vacuity): one economy under
  two ballots.

| | votes by claims | one household one vote |
|---|---|---|
| who pays the upkeep at date 0 | wages | capital income |
| pay net of the cost of work, after the levy | 42 | 48 |
| what the owner owes | 0 | 10/3 |
| each worker's hours, squared | 240 | 240 |
| compute at date 1 | below demand, rent positive | meets demand, no rent |

## NEGATIVE

- `levy_on_hours_moves_output_NEGATIVE`: drop the head charge. If labour's
  part of the levy is collected on hours, output at the same capital and
  capacity moves with the split.

## Gaps

- Labour's part of the levy is a head charge, owed by labour share. A vote
  on a levy collected on hours is **OPEN**.
- Wealth does not change hours.
- The capital range is assumed in this file. `CompleteLoopVoteRange` derives
  it for small capacity floors.
- Voters look one date ahead, on two questions taken one at a time.
