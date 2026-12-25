# Firms with a better technique, power over prices, and debt they cannot pay

Module: `CoreFirmPower.lean`. Label: **PARTIAL**, with the limits named below. Author: Shehzad Ahmed.

`CoreFirmLives.firm_loop` (**PROVED**, on main) lets firms enter, leave and
fail inside the core, on two conditions: constant returns, and every firm
using the sector's one best technique, taking prices as given, with no debt.
Its stated limits name what is missing: no firm keeps a better technique to
itself, no firm has power over prices, and failing is not bankruptcy because
there is no debt. Older files cover parts of this away from the core:
`HeterogeneousFirmTechnology` (selection by productivity, fixed cost and
capacity) and `EndogenousEntryScale` (selective entry, and no price-taking
equilibrium under a fixed setup cost). Neither is joined to the core loop.

This file states the three missing pieces at the level of one firm, exactly,
with the boundary of each.

## Results

- `capped_better_firm` (**PROVED**): a firm with a technique `q > 1` times as
  good, kept to a size cap, has a best plan: run at the cap. Its profit is
  bounded. The cap is what the core lacks.
- `price_power` (**PROVED**): a firm that sets its price against demand
  `a - p` at unit cost `c < a` does best at `p = (a + c) / 2`, above unit
  cost, selling less than at `p = c`. Power over prices breaks the core's
  price, which is pinned to unit cost.
- `bankruptcy_books` (**PROVED**): a firm with assets `V`, debt `D` and a loss
  `L` leaves its owners `max (V - L - D) 0` and a shortfall
  `max (D - (V - L)) 0` to its lenders. Owners never lose more than they
  put in; the shortfall is named, not hidden. This is the accounting a
  bankruptcy rule would have to carry into the core, where today the shared
  levy of `CoreHits` pays instead (`CoreFirmLives.alone_NEGATIVE` shows
  holders alone paying breaks equal returns).
- `power_witness` (**PROVED**): numbers for all three.

## NEGATIVE

- `uncapped_better_NEGATIVE` (**PROVED**, resting on
  `CoreFirmLives.better_firm_NEGATIVE` by name): without a cap, at any prices
  where the common technique breaks even, the better firm has profit without
  bound. So no equilibrium at the core's prices contains such a firm at a
  chosen size; either its technique spreads, its size is capped, or prices
  move.
- `price_taking_NEGATIVE` (**PROVED**): at the unit-cost price a firm with
  power over prices gains strictly by raising its price. The core's
  allocation is not one such a firm would carry out.

## Limits

- **PARTIAL / OPEN**: an equilibrium of the complete loop with such firms is
  not built here. What is proved is each piece's exact one-firm boundary and
  why the core's prices cannot simply be kept. Joining a capped better
  technique, price-setting firms, or firm debt with default to
  `CoreFirmLives.firm_loop` stays open, as does who bears a shortfall inside
  the loop (owners, lenders, or the levy).
- Demand `a - p` and one debt are the simplest forms. Nothing here decides
  how many such firms there are.
