# Stocks that wear at unlike rates through use

Module: `CoreWear.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

In `CoreSectors` every stock of capital wears at one rate. Here the wear of a stock has
two parts. One comes with age and is the same for all. The other comes with use: a
sector that makes one unit of its good uses up the part `ν g` of it to mend its own
stock. So each stock has its own rate of wear, which moves with how hard it is worked.

## Results

- `mk_worn`, `worn_reg` (**PROVED**): a network with wear by use is again a network, with
  less left of what each sector makes.
- `rate_eq` (**PROVED**): the rate of wear of each stock. It is the common rate, and
  `ν / (1 - ν)` times output over capital, over the stock's weight.
- `wear_node` (**PROVED**): at every node of the core each stock rolls on as the old stock,
  less its own wear, and what is put into it. Each holder of a stock bears that stock's
  wear by share. What each sector makes covers the mending first. After its own wear
  every stock returns the same, and no firm of any size makes a profit once it pays for
  the wear that its use brings.
- `wear_loop` (**PROVED**): the complete loop with no last date and all of this at every node.
- `wear_witness` (**PROVED**): yearly numbers, two sectors. One stock wears faster than the
  other at every node, whatever the shocks.

## NEGATIVE

- `one_rate_NEGATIVE`: when two sectors' use wears their stocks unlike, no single rate of
  wear is right for both, at any node.

## Limits

- The part of wear that comes with age is one rate for all stocks. Unlike rates of that
  part move the best split of capital with the amount of capital, and they stop the core
  (`CoreSectors.unlike_wear_NEGATIVE`). OPEN.
- A stock is mended with its own sector's good, by a fixed part of what the sector makes.
- Wear is known when use is. No shock wears one stock alone.
- Each rate of wear by use is below one. That it is zero or more is meant and is not asked for in the theorems.
- The rest is as in `CoreSectors`.
