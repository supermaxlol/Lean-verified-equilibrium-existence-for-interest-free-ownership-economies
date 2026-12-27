# A market for claims when capital can't be turned back into goods: finite trees, under a reading

Module: `CoreClaimsTree.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Status: PROVED, under a reading. An equilibrium exists on a finite tree when capital and the worth of all claims are read in a band. `CoreClaimsBand` proves that the
band is never left, and `CoreClaimsForever` drops the last date. `CoreClaimsForever.claims_market` is the theorem to cite.

In the core a claim is always worth one good, because capital can be eaten. Here capital wears down and is added to, and is never eaten.
Old claims are sold among households at every node, also where financing is shut. Claims are counted by what they are worth, so each household
has the core's problem with financing always open.

* `nextK`: capital out of a node. People build until capital is worth what it costs, and what is there already stays.
* `VoteEqM`: an equilibrium with a market for claims and votes on the levy's split and on compute.
* `heldM_exists`: it exists under the reading, for households with or without labour.

What a ballot takes as given: returns, and with them the prices of claims, and incomes at other nodes.
