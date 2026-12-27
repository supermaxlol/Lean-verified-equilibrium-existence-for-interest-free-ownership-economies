# What a claim on one sector's stock is worth against a claim on another's

Module: `CorePartPrices.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

This gives prices at which nobody trades in the end, because people are alike in proportion. It is not a
theory of a stock market.

In the core one claim shares in every stock and is worth one unit of the good, since a unit of the good can
be put into any stock and capital moves freely at the start of a date. When a shock damages one
stock and only its holders bear that damage, claims on the stocks no longer return the same
(`CoreHits.alone_NEGATIVE`), and `CoreHits` leaves their prices open. Here they are found.

## The market for parts

A claim on the whole can be split into **parts**, one for each stock. Holding the whole is holding each part
in the sectors' own proportions `pK N g`, and those add up to the sectors' stocks. A part bought at a node
pays at the next node what its stock pays. The vote's split stays as it is: work pays the same
part of the total damage as before. Of the rest, which falls on claims, each part
bears its own stock's damage alone and nothing of the others' (`partRet`). Nobody sells what they do not have.

## Results

- `part_eq`, `parts_make_whole` (**PROVED**): what a part returns, and that the parts together
  return what the whole does.
- `same_price` (**PROVED**): everybody puts the same worth on a part (`partPrice`): the mean of what it
  returns, weighed by how much a unit is worth to them after each shock.
- `whole_is_one` (**PROVED**): the parts of one claim on the whole cost one unit together. So nobody gains by
  splitting claims or joining them.
- `parts_best` (**PROVED**): at these prices no plan of separate parts, for ever, does better than holding the
  whole.
- `parts_clear` (**PROVED**): with everybody holding the whole, what all hold of a part is that sector's stock at the next date.
  So each part's market clears, and the core's equilibrium stays as it is.
- `dearer_if_safer` (**PROVED**): per unit of stock, and with the same return before damage, a stock that
  is never hit harder than another costs at least as much, and more if it is spared at some next node where
  claims pay.
- `price_pos` (**PROVED**): a part costs more than zero when damage never exceeds what wear leaves of a stock.
- `part_witness` (**PROVED**, non-vacuity): yearly numbers, two sectors, two households in proportion. A bad
  year damages the second stock only. The first part costs more than one unit and the second less, both above
  zero, at every node.

## NEGATIVE

- `one_price_NEGATIVE`: if every part cost one unit, and one stock is hit harder than another after every
  shock, then holding the whole is not best. Moving to the other part gives more at every next node and
  costs nothing.

## Limits

- **People are alike in proportion**: the same patience and curvature, and claims in proportion to
  labour. People who differ would trade risk with each other, and that changes the core. **OPEN**.
- Financing is open at every node.
- A price holds for one date ahead. At the start of the next date a unit of any stock is worth one unit of the
  good again, because capital moves freely. Where financing is shut a gain on a claim lasts
  (`CorePriceWhenShut`). For parts of a claim, capital that can't be turned back into goods
  is **OPEN**. For the whole claim see `CoreClaimsForever`.
- Unlike wear with age stays **OPEN**. The damage is data, as in `CoreHits`.
