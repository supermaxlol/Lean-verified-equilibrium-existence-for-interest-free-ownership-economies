# Wealth, finance, options and influence read from the complete core

Module: `PowerFromCore.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stages 1817, 1865 to 1880, 1954 to 1960, 1969 to 1973 and 1996 to 2024 speak of wealth,
claims, income, finance, reserves and options. They take the numbers as given. Here the
numbers come from the core's vote equilibrium with no last date. A household's record in
those stages is filled from its claims, the return on them and its wages, at each node.

Whole numbers are read at a scale: `units s x` is the whole part of `s * x`.

## Results

- `claims_derived` (**PROVED**): claims brought into a node are what was saved one date
  before. They add up to capital, and what they pay is their share of capital's income.
- `means_add_up` (**PROVED**): claims and wages are all that households have, and it
  is capital's income and net wages.
- `loss_shared` (**PROVED**): when capital earns less in one state than in another, each
  holder bears its own share of the gap. Nothing is owed to a holder by promise.
- `backed` (**PROVED**): after any shock, claims are worth at least `1 - δ` of what was
  put in. So depreciation is a haircut that always suffices, and a facility within it is
  covered at every next node.
- `wait_iff`, `can_wait` (**PROVED**): how many dates a household can live from its
  claims, when returns are uncertain.
- `more_claims_more_options`, `gap_passed_on` (**PROVED**): two households with the same
  labour. The one with more claims can choose all the other can. An heir gets the gap in
  claims times their return.
- `power_filled` (**PROVED**): Stage 2013's share of a holder tends to its true share of
  claims as the scale grows, and Stage 1869's weight, after all wealth is put into
  infrastructure, ranks households by means when other stocks are alike.
- `workers_stay_in` (**PROVED**): there is one scale at which every household with
  labour can wait and invest in the sense of Stage 2024, at every node.
- `power_witness` (**PROVED**): one economy with a worker and three owners.

## NEGATIVE

- `waiting_test_NEGATIVE`: Stage 1996's test ignores the return. A household passes it for
  three dates and has run out at the third.
- `drops_out_NEGATIVE`: an owner who never works and is less patient. At every scale it
  can neither wait nor invest from some date on. So labour cannot be dropped in
  `workers_stay_in`.

## Limits

- The record's other entries are data: organisation, information, rights, health and
  schooling. So are the thresholds of 10 and 20 in Stage 2020. What they should be is a
  judgement.
- Each household has one amount of labour everywhere, and one ballot and voting rule serve
  every node (`CompleteLoopVoteTreeCut.VInf.Plain`).
- The core has no energy, land or transport apart. Stage 1969's list is wider.
- `Stage 1955` calls a claim eligible from supplied figures. `backed` supplies them for
  claims on the core's capital, and for no other asset.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1865, 1869, 1876, 1880, 2003, 2013, 2017, 2018: wealth, claims and weights are read from the core, not given.
- 1817, 1955, 1970, 1971, 2002: claims, the terms of finance without a promised return, and what claims are worth as backing.
- 1954, 1956, 1960: the ownership and income that the private proofs speak of.
- 1969, 1973: output and capacity through `NodeLinks`, with the limits below.
- 1996, 1997, 2020, 2022, 2024: waiting, options, what an heir gets, and who stays above the threshold.

The older statements and their labels are unchanged. This result stands beside them.
