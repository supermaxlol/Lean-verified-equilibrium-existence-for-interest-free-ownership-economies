# The price of an old claim where nothing new can be built

Module: `CorePriceWhenShut.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In the core a claim is worth one unit of the good where financing is open, because a unit of the good can be turned into
a claim there. Where financing is shut no goods can be turned into claims. A household may keep at most what wear leaves
of its own. The core lets nobody buy an old claim from another there. Here they may, and the price is found.

## The budget

A household brings in claims. Each pays its dividend and leaves `1 - δ` of a claim (`eatO`). The household turns `o` of those into
goods, one for one. It buys and sells old claims at `q`. Where financing is shut, `o` can't be negative: goods can't be turned into
claims. That is why `q` can't be below one: whoever holds a claim would turn it into a good. And it is why `q` is
one where people keep less than the limit allows: they turn claims into goods there.

## Results

- `claimPrice`: the price. It is one where the limit does not bind. Where it binds, it is the mean over the next nodes of
  `β (c'/c) ^ (-σ) (r' + (1 - δ) (q' - 1))`. The last term is the gain on what wear leaves of the claim. So a price above one
  tomorrow is part of the price today.
- `claim_fix` (**PROVED**): the rule above. It ends, because at most `k` closures come in a row.
- `price_is_mean` (**PROVED**): the mean equals the price at every node, also where the limit does not bind, and the price is
  never below one. This is what the household's own best plan in the core says.
- `trade_best` (**PROVED**): with no last date, no plan with any trade in old claims at this price does better than the core's plan.
- `same_price`, `market` (**PROVED**): for people alike in proportion the price is the same, whoever computes it. So the market for old
  claims clears with nobody trading, and the core's equilibrium stays as it is.
- `dear_when_short` (**PROVED**): an inequality in one node's output, levy and capital under which the price is above one.
- `shut_witness` (**PROVED**, non-vacuity): yearly numbers, a country that starts with one unit of capital, and an institution out
  of order that its levy rule repairs. At most two closures come in a row. At the first date an old claim costs more than one.

## NEGATIVE

- `one_when_shut_NEGATIVE`: where the price is above one, a price of one does not clear. Every household has a plan that buys
  more and is ahead for good, and nobody sells.

## Limits

- Nobody trades in the end, because **people are alike in proportion**. It is not a theory of a stock market. Trade between
  people who differ would change the core. `CoreClaimsForever.claims_market` has it, in an economy of its own.
- The price never falls below one, because a claim can always be turned into goods. In
  `CoreClaimsForever` capital can't be turned back, and `CoreClaimsPrice.cheap_witness` has a price below one.
- The closures are those of the levy rule. They are data of the tree.
