# When a claim costs more than new capital, and when less

Module: `CoreClaimsPrice.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CoreClaimsForever.claims_market` gives an economy in which capital can't be turned back into goods and old claims are traded at one price. This file says when that price is
one, above one and below one.

1. **PROVED: what a claim costs is what it brings next.** `save_le`: for everybody, what a claim pays at the next nodes, weighed by patience, chance and need, is no more than what
it costs now. `save_eq`: the two are equal for everybody who holds claims. The proof is a small move between one node and the next, with no last date.

2. **PROVED: above one where little capital meets shut financing.** `dear_when_shut`: at a node with financing shut nothing can be built. If all would want to eat less than there
is to eat while a claim costs one or less, then a claim costs more than one. This holds in every equilibrium, and people may differ in patience, curvature, wealth and work.

3. **NEGATIVE: a price of one at every node.** `price_one_NEGATIVE`: take a household that owns the part `x` of all claims at the start and has `β (1-δ)^(1-σ) < 1`. From some
level of first capital on, no equilibrium has a price of one at every node. The level depends on `x`, on that household's patience and curvature, on wear and on technology, and
on nothing else. When financing is always open, some claim then costs less than one, and nothing is built at that node (`price_below_one`). The core sets the price at one by letting old
capital turn back into goods. Here is what that hides.

4. **PROVED: the core is the case of a price of one.** `core_is_one`: when financing is always open, an equilibrium of this market with a price of one at every node is the same thing
as a core equilibrium in which capital never falls faster than it wears.

5. **PROVED, two worked examples.** `dear_witness`: yearly numbers, wear 8% a year, an owner without work with patience `0.94` and a worker with patience `0.96`, both with curvature `3/2`.
Financing is shut at the first date, first capital is one, and a claim costs more than one there. `cheap_witness`: the same people with financing always open and a large first capital.
Some claim costs less than one.

**Limits.**
* In `dear_witness` first capital is less than a tenth of a year's output. That is a very poor start. The other numbers are yearly. Nothing here is fitted to data.
* `cheap_witness` holds for a first capital that is large enough. How large is not given, so it is no calibration.
* `price_one_NEGATIVE` asks that some household with claims at the start has `β (1-δ)^(1-σ) < 1`. This rules out very patient owners with high curvature. If every owner is like that, the
question is OPEN: they may spread a large capital so thinly over time that a price of one lasts.
* `core_is_one` asks that financing is always open. At a node with financing shut nobody can buy a claim in the core, and here anybody can. So the two are different economies there, even at
a price of one.
* The price is for the whole claim. Prices for the parts of a claim are in `CorePartPrices`, for the core's own rule.
* `dear_when_shut` gives a condition that is enough. It is not needed. By how much the price is above one is not said.
