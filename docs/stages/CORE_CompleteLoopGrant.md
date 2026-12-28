# An equal grant out of claims' income, when people foresee it

Module: `CompleteLoopGrant.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

A part `θ` of output is taken out of what claims earn and goes to every household alike, at
every date. Everybody knows it when they plan. Does this give people a lasting part of
ownership?

**How it is built.** What claims get of output and what work gets are two numbers of the
core's production. The economy with the grant is the core with `α - θ` for claims,
`ω + θ` for people, and for each household its part of that sum: `ω` times its labour and
an equal part of `θ` (`grantD`). So `complete_no_last_date` applies as it stands. Nothing
is added to output, and the goods balance names the same uses.

## PROVED

- `grant_no_last_date`: the complete loop with no last date and with the grant foreseen, for
  every levy rule within the limits. Households that never work have income now, so no
  condition on their patience is needed.
- `grant_income`: what each household is paid: its wage, an equal part of `θ` of output, less
  its part of the levy on both.
- `everybody_eats`: one floor above zero under the consumption of every household at every
  node, also of one with neither work nor claims at the start.
- `sold_at_par`: a grant paid in claims that may be sold at book value leaves each household
  the same choices as a grant paid in goods.
- `right_floor`: an equal right to `θ` of output that **can't be sold** gives everybody at least
  the part `θ / (α N)` of what claims earn out of output, at every node, before the levy.
- `lock_floor`: when each date's grant is claims that can't be sold for `T` dates, a household
  holds at least `g (1 - (1 - δ) ^ T) / δ`, for grants of at least `g` a date. This is
  accounting along one path.
- `grant_witness`: yearly numbers. The second household never works, owns half of all claims at
  the start and is less patient. The grant is 1% of output. It eats at every date, above
  one floor, and holds no claims at dates that never stop coming.

## NEGATIVE

- `grant_eaten_NEGATIVE`: a grant that may be sold gives ownership no floor. In a certain future,
  a household less patient than another of the same curvature holds no claims at dates that
  never stop coming, whatever the grant is and whatever the household started with. It
  eats the grant. So consumption has a floor and ownership has none.
- `no_lock_NEGATIVE`: with a lock of no dates the floor of `lock_floor` is zero.

## What this says

A grant puts a floor under what people use. It puts one under what they own only when the
thing granted can't be sold. `right_floor` is arithmetic on the income of one node.
`grant_eaten_NEGATIVE` is about an equilibrium. No theorem here puts the two in the same one.

## Limits

- Labour, the ballot's limits and the voting rule are the same at every node in
  `grant_income` and `grant_eaten_NEGATIVE` (`VInf.Plain`).
- The grant is out of claims' share of output, `θ < α - thi * lbar`. It lowers the return on saving,
  and people count that.
- The part of the levy that falls on wages falls on the grant too.
- `grant_eaten_NEGATIVE` needs a certain future, open financing and equal curvature. With real risk and unlike
  curvature see `CompleteLoopRiskRunsOut.grant_sold_again`: the grant is sold off again there too.
- For `lock_floor` no equilibrium is given here. `CompleteLoopLock` has one in which a small fixed part of
  each grant is locked for good. A lock on the whole grant is OPEN.
- The grant is a given number here. Nobody votes on it.
