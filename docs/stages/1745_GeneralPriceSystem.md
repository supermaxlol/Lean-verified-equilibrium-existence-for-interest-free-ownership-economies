# Stage 1745 -- GeneralPriceSystem

# General price system (Stage 1745)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1738 closure/scope drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
base object and imports no neighbouring stage.

**Headline.** The compute price in the base is general beyond the
unit-cost pin: `general_price_system_PARTIAL` composes Stage 1320
`endogenous_clearing_exists` (a clearing tuple exists at supplied
technology/capacities with positive quantity), `clearing_regimes`
(every clearing price is either the unit-cost pin with slack
capacity or strictly above unit cost with capacity binding and
positive scarcity rent), and `clearing_price_unique` (the clearing
price, quantity and money holdings are unique across clearing
tuples). The price system is thus a two-regime system, not a pin.

**Kill criterion applied.** Technology, capacities, unit-cost
inputs `q a` and the clearing predicate's other coordinates are
supplied; identifying this price as the price inside the Stage 1656
joint tuple at tuple dates, or a general multi-good price vector
with tatonnement, would need new supplied identification fields.
Per the kill criterion this stage stops at PARTIAL.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology `A α γ K L`, cost inputs `q a`, capacities `cap` | Supplied |
| Clearing existence, two-regime classification, price/quantity uniqueness | Derived (Stage 1320 legs) |
| Price inside 1656 tuple; multi-good vector; price dynamics | Not claimed; PARTIAL residual |

**NEGATIVE.** `no_clearing_below_cost_NEGATIVE` (base
`no_clearing_below_cost_or_capacity`): no clearing tuple exists
below unit cost, and none at all at nonpositive total capacity --
the general price system has a floor and a feasibility boundary.

**Non-vacuity.** `witness_concrete`: base clearing witness at
price `2` above unit cost `1`, scarcity rent `(2 - 1) * (1 / 4)
= 1 / 4` (binding regime, not the pin).

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the existence headline on `Fin 1` at unit aggregates, `α = γ = 1/2`, unit cost inputs and unit capacity. `hcapPos_drop_NEGATIVE` drops positive total capacity in the same model at zero capacity; the existence conclusion is false there. No hollow leg identified in the existence conclusion.

**Status: PARTIAL (BRIDGE). Two-regime general price at supplied
technology/capacities; in-tuple price identification remains
open.**
