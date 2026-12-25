# The complete loop with no last date: a one-page guide

This guide describes one theorem, `complete_no_last_date` in
`formal/CompleteLoopVoteTreeJoin.lean`, at head `95a7015e`. It is proved in
Lean. What follows is what it says, in plain words, and where it stops.

## The economy

Households own claims on the capital of the economy. They work, they consume,
and they save by carrying claims into the next date. Production uses capital,
labour and compute capacity. Compute capacity wears out and is rebuilt from
the rent it earns. An institution keeps financing open. It charges a levy,
which households vote on: they vote on how the levy is split between claims
and labour, and on how much is invested in compute. At each date a shock can
come, for example a cut to the institution's budget, which can shut financing
for a time. There is no last date: after every history of shocks, there is a
next date.

## What is assumed

- The people, the technology and the starting claims are given, and they meet
  the standing conditions of the model (`VoteBase`): patience between zero
  and one, positive starting capital and capacity, and the like.
- Each household either has some labour, or never works and is impatient
  enough that living off its claims is worth a finite amount
  (`β (1 - δ) ^ (1 - σ) < 1`).
- Every shock is possible after every history, and the chances add up to one.
- The levy rule stays within two limits: the levy never costs more than a
  fixed share of output, and financing is never shut for more than a fixed
  number of dates in a row.
- The institution starts in a state where it can work.

## What the theorem proves

For any levy rule within those two limits, there is an equilibrium with no
last date. In it, at every node of every shock history:

- each household's plan is its best plan, given the risk;
- claims add up to the capital there is, and no household is in debt;
- no ballot on the levy split, and no ballot on compute investment, is beaten
  by a winning group of voters;
- every unit of output is used by a named use: consumption, keeping capital
  up, building compute capacity, the levy, and the institution's costs;
- the settlement between one date and the next holds: what a household
  carries out of one date is what it brings into the next;
- capital stays between two fixed bounds, and compute capacity stays between
  two fixed bounds, at every date, however long the history.

With chosen hours (`complete_hours`), the labour market also clears at every
node, and each household's hours are its best choice.

The same holds for named rules: the tight rule, the rule that refills after
cost surges that last (if there are only so many of them), and any change of
the rule that keeps the two limits. A worked example (`risk_witness`) has
chosen hours, votes by claims, the tight rule, and a budget cut with chance
one in four after every history. A second example (`owner_risk_witness`) has
one household that owns all claims at the start and never works.

## Where it stops

- The levy rule itself is not chosen by vote in this theorem. That is proved
  in other files, under extra conditions, and it does not cover owners who
  never work.
- The theorem does not say the equilibrium is the only one.
- A shock nobody forecast is not in this theorem. Planning again after one is
  proved in `CompleteLoopSurpriseInfinite`, from a start inside the bands.
- Cost surges that last must be bounded in number. Surges that pass need no
  bound, and are paid from a reserve in
  `CompleteLoopRepairReserveInfinite`.
- A household with neither labour nor claims leaves no equilibrium
  (`no_means_inf_NEGATIVE`). Whether the impatience condition on owners who
  never work can be dropped is open.
- In this theorem a vote on the levy split changes who pays and leaves hours
  as they are. A split vote that moves hours is proved only for finite
  trees, with scarce compute and some labour in every household, and is not
  joined to the tree with no last date.
