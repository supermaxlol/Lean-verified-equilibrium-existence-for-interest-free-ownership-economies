# The complete core at its edges: a pair of outcomes, floors, interest, crowds and a stock

Module: `CoreAtTheEdges.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The older capstones 1728, 1758, 1769 and 1781 end in lists of what lies beside the core:
whether its outcome is unique, whether shares have a floor, a bank that promises
interest, a foreign rate, a crowd of small households, emissions and zakat. Each is
answered here from the core's own equilibrium, or refused by a counterexample.

## Results

- `true_pair` (**PROVED**): households are of one kind, with first claims in proportion to
  labour, and the ballot leaves room. Then there are two vote equilibria with no last
  date whose splits differ at every node. So the outcome is not unique. `CompleteLoopOneOutcome.one_outcome` says when it is.
- `shares_have_no_floor` (**PROVED**): of two owners who never work, the less patient
  one's share falls below every number above zero, for good. So no floor on shares
  comes with the core.
- `floor_by_rule` (**PROVED**): a rule that takes a part `r` of all claims at each date
  and hands it out by fixed parts `e` keeps every share at `r * e` or above, and no
  smaller part does.
- `fixed_promise` (**PROVED**): take any household that carries claims at a node of the
  core with financing open. A promise of a fixed return that is above what claims
  return in some state is short in that state when claims stand behind it. A promise
  that is never above them is worth no more to the household than claims. This is a
  bank with interest beside the economy, and a foreign rate too.
- `crowd` (**PROVED**): read household `j` of the core as a crowd of any size `m`, with
  equal parts of its start and its labour. An equal part of its plan is a best plan
  for each member, at the same prices. So the core's equilibrium is already one with
  a crowd of each kind, and nothing has to be sent to a limit.
- `stock_in_band` (**PROVED**): emissions are a rate times output. Along every history
  the stock of carbon lies between two straight lines set by the core's band. When
  the lower line rises, every budget is passed by a date one can name, and when the
  upper one does not rise, none above the start is.
- `zakat_on_claims` (**PROVED**): one round of a levy of one fortieth on the core's
  shares, handed out by head, gives everybody a least share.
- `atlas_in_one_core` (**PROVED**): four negatives of Stage 1728, for one economy.

## Limits

- `floor_by_rule` and `zakat_on_claims` are about shares after a rule. A core in which
  households foresee such a rule is not built.
- `fixed_promise` is at one node. A whole economy with banks is refused here, not
  built.
- People born at each date are not in the core. Whoever will ever be there has to be
  named at the start, with labour and no claims if need be.
- The emission rate, the sink and the budget are data. The rate and the threshold of
  zakat are rules of religion.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1758 R6 and 1781 R6: a true pair of equilibria, beside `CompleteLoopOneOutcome.one_outcome`.
- 1758 R8, 1781 R8, 1793, 1801, 1802, 1805, 1808 and 1812: no floor on shares comes with the core, and what a rule gives.
- 1728: the negatives in one economy.
- 1769 items 3, 4, 5, 9 and 10: a crowd of households, a bank with interest, a foreign rate, emissions that follow output, and a round of zakat on the core's shares.

The older statements and their labels are unchanged. This result stands beside them.
