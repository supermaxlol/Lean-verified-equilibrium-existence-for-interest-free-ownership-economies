# Who sets the order, who votes, and who tells the truth

Module: `AgendaAndTurnout.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1874 adds up rankings and shows a majority cycle. Stages 1993 and 2030 count items
on an agenda and people in a vote. All three leave open what the order of votes does,
what absent voters do, and whether voters gain by a false ranking. This file treats
the three, within the limits below.

`MedianStrategyProof` has the good case: with choices on a line and one peak each, no
one gains by a false report. The cases here have no such line.

## Results

- `last_wins` (**PROVED**): votes are taken two at a time, and the winner meets the next
  proposal. When each proposal beats the one before it, the last one wins. So in a
  majority cycle, whoever sets the order can bring any proposal of the cycle through.
- `top_wins` (**PROVED**): a proposal that beats every other one wins under every order.
  So the power over the order lives only where there is no such proposal.
- `turnout_iff` (**PROVED**): the result among those who voted stands, whatever the absent
  would have said, exactly when the winning side is more than half of everyone.

## Witness and NEGATIVE

- `order_witness`: the cycle of Stage 1874, with three orders and three winners.
- `false_ranking_NEGATIVE`: under the count of Stage 1874 a voter gets a better result
  with a false ranking than with the true one.
- `low_turnout_NEGATIVE`: three to two among five of eleven voters, and the absent could
  turn it.

## Limits

- Votes two at a time are cast as people prefer at that vote. Looking ahead along the
  order is not treated.
- That every fair way of adding up rankings has some such fault is the theorem of
  Gibbard and Satterthwaite. It is not proved here.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1874: a false ranking that pays, and the order of votes.
- 1993: who sets the agenda.
- 2030: turnout.

The older statements and their labels are unchanged. This result stands beside them.
