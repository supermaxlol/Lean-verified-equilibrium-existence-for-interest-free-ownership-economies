# Stage 1693 -- ComputePriceGeneral

# Compute price general (Stage 1693)

Roadmap closure 1667--1696, Milestone 48, Stage 1693:
`ComputePriceGeneral`. Integrated in v2.34. Classified COMPOSE by the overlap audit. The Stage 1656
price leg is the unit-cost pin. Stage 1320 proves the general
compute price: floor at unit cost, slack pin or unique scarcity
price above it rationing demand to capacity. This stage states
that as the general price theorem replacing the pin.

**Results.** `compute_price_general`: a clearing price exists, is
unique, lies at or above unit cost, and is either the pin (slack)
or strictly above it with quantity at total capacity (binding).
`scarcity_price_unique`: when demand at unit cost exceeds
capacity, exactly one price above unit cost equates demand to
capacity (Stage 1320 `scarcity_price_exists` composed).

**Built on.** Stage 1320 `endogenous_clearing_exists`,
`clearing_price_floor`, `clearing_regimes`,
`clearing_price_unique`, `scarcity_price_exists`,
`witness_clearing`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives, capacities, positivity | Supplied |
| Clearing price, its floor, regime, uniqueness | Derived |
| Scarcity price under binding demand | Derived, unique |
| Price at a Stage 1321 tuple date in binding | Not identified here; Stage 1695 |
| Price dynamics / discovery in compute market | Not claimed (1690 is scalar) |

**NEGATIVE.** `pin_not_general_NEGATIVE`: binding witness price
`2` strictly above unit cost `1`; the pin is not the general
price.

**Non-vacuity.** `witness_concrete`: binding witness clearing with
quantity at capacity `1 / 4`.

**Status: PROVED (COMPOSE).** The compute price is general:
pin in slack, unique scarcity price in binding. The Stage 1656
unit-cost-pin residual is closed at the level of the clearing
theorem; identification with tuple dates remains Stage 1695's
named join.

**Not claimed.** That every Stage 1321 date is slack, or a price
path.

Strict witness: `headline_witness` applies the headline at concrete primitives and capacity `1 / 4`, stating the full conclusion. Strict NEGATIVE: `capacity_one_drop_NEGATIVE` drops the binding-capacity hypothesis.
