# A market for claims with no last date

Module: `CoreClaimsForever.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Status: PROVED.

Capital can't be turned back into goods. Old claims are sold at every node, also where financing is shut. `CoreClaimsBand` finds an equilibrium on every finite tree, in one band.
Here the trees grow, and the equilibria converge to one with no last date.

* `not_trade`: whoever starts with claims can always keep what wear leaves of them. Whatever claims cost, it eats at least a number that doesn't see the tree. This is the safe
  plan that the limit needs, and it differs by cut, because prices do.
* `market_limit`: the laws at each node, best plans and the votes' slopes pass to the limit.
* `claims_market`: for every economy of the core there is an equilibrium with a market for claims and no last date. People plan best for ever, and no decisive coalition gains from another
  split or another investment share. Worked examples at yearly numbers are in `CoreClaimsPrice`, which also says when the price is one, above one and below one.
* `price_ruleF`, `goodsF`: capital is never eaten, a claim costs at most one where financing is open, and every use of output is named.

## Limits
- Curvature is above one for every household. An owner without work has to meet `β (1-δ)^(1-σ) < 1`, as in the core. It rules out very patient owners. Not shown to be needed here.
- Votes take the prices of claims as given. A gain is read weakly, as in the core.
- Prices are bounded. The band can be very wide, and nothing says that prices stay near one.
- Nothing here says that a price is at most what later payments are worth to one holder.
- One outcome is not claimed.
