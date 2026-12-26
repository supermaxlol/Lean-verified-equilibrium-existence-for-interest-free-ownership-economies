# A market for claims: prices stay in a band on every finite tree

Module: `CoreClaimsBand.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Status: PROVED on finite trees.

`CoreClaimsTree` finds an equilibrium when capital and the worth of claims are read in a band. Here the band is found from technology and people alone, and no equilibrium
leaves it.

* `eats_fl`: a household that comes into a node with one part in `N` of all claims, or more, never eats near nothing. With work it can live on its pay. Without work it can
  always not trade. The bound counts from the node that is entered, not from the node where it bought. It holds at a last date too.
* `claims_range`: the band is never left. Too little capital, or claims worth too little, would make everybody want to save more than there is. At a node with financing shut,
  claims worth too much would bring so little that whoever holds many would sell. It goes back from the next open node, `k` steps at most.
* `claims_on_every_tree`: an equilibrium on every finite tree, with one band for all of them.
* `price_rule`: capital is never eaten. With financing open a claim costs at most one, and less than one only where nothing is built.
* `goods_balance`: every use of output, named.

At a last date claims are worth nothing (`last_zero`), while the reading there gives at least `v0`. No return uses that reading, since nothing comes after.

## Limits
- The tree is finite. `CoreClaimsForever` has no last date.
- Votes on the split and on compute take the prices of claims as given.
- The band is proved to exist and is not computed. Uniqueness is not claimed.
- Curvature `σ` is above one for every household.
- A household without work has to meet `β (1-δ)^(1-σ) < 1`, that is `β < (1-δ)^(σ-1)`. It rules out very patient owners when wear or curvature is high. The core asks the
  same with no last date. The proof uses it to bound what an owner eats. It is not shown to be needed here.
- After a last date the capital that wear leaves is worth nothing and stays unused. `goods_balance` is about output, not about that capital.
- The band can be very wide. Its top grows by a factor with each closure in a row. So prices are bounded, and nothing says that they stay near one.
- Nothing here says that a price is at most what later payments are worth to one holder.
