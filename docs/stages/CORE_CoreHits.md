# A shock that damages one stock, and who pays for it

Module: `CoreHits.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In `CoreSectors` and `CoreWear` a stock of capital wears by rules that are known a date
ahead. Here a shock may damage one stock and leave the others whole. The damage to each
stock may be different after every history, and people know its chances.

The damage is mended out of the same date's output, and what that costs is levied beside the
institution's levy. So everybody who holds claims shares the loss, and the vote on the
split says how much of it falls on work. Where a ballot leaves only one split, all of it
falls on claims.

## Results

- `hit_node` (**PROVED**): at every node of the core each stock loses its own damage and is
  mended. The damage is paid in full by named people, and the mending is a named use of
  output.
- `hit_loop` (**PROVED**): the complete loop with no last date and all of this at every node.
  One bound comes first, and damage below it never destroys more than the stock.
- `owners_bear` (**PROVED**): where the split is one, each household pays by its claims and
  work pays nothing.
- `hit_witness` (**PROVED**): yearly numbers, two sectors. A cut damages the second stock and not
  the first, and claims pay for it by the rule there: the ballot at such a node allows no
  other split, so nothing was decided by the vote.

## NEGATIVE

- `alone_NEGATIVE`: let the holders of a damaged stock pay for it alone. When a shock hits
  two stocks unlike, for their size, claims on them no longer return the same. The core
  has one return for all claims, so it can't say what people would then hold.

## Limits

- **Inside the proof the damage works as an extra levy that follows the shock.** In
  `HitNode.roll` and `HitNode.roll_claim` the damage and the mending cancel, so they name the
  flows and do not derive them.
- **Damage comes after production.** The hit stock still yields in full at that date, and
  nothing is missing at the next, because it is mended. A stock that yields less while it is
  damaged is not here.
- **The damage is a part of the date's output**, `x n g`, and not a part of the stock. Damage and the
  institution's levy together stay within the core's bound on levies, so a disaster that
  destroys most of a stock is not here.
- Damage is always mended at once, also at a node with financing closed. A stock that is lost
  and not rebuilt is **OPEN**. It needs wear that differs by node inside the core.
- Everybody holds the stocks in the same parts. Whoever wants to hold only one stock, and
  bear its shocks alone for a better price, is not here. That needs a price for claims
  on one stock against another. `CorePartPrices` has it for people alike in proportion, where nobody
  trades in the end. For people who differ it is **OPEN**.
- One vote sets the split of the institution's levy and of the damage together.
- Wear with age is one rate for all stocks, as in `CoreSectors`.
