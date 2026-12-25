# Capital that starts in the wrong sectors

Module: `CoreWrongSectors.lean`. Label: **PARTIAL**, with the limits named below. Author: Shehzad Ahmed.

`CoreSectors.sector_loop` (**PROVED**, on main) gives the complete loop with a
named stock in each sector. Its stated limit is that the first stocks are
already in the best proportions: each stock is `CoreSectors.pK N g` times the
first capital. An economy that starts with its capital in the wrong sectors is
not covered there, and `CoreSectors.split_best` says no other split of the
inputs makes more final output.

This file follows the stocks themselves from a wrong start. New capital is put
where the best proportions say (`pK N g` of each date's new capital goes to
sector `g`, as in `CoreSectors.newCap`), and old stock wears at rate `δ`.

## Results

- `deviation` (**PROVED**): the gap between a sector's stock and its best
  share of all capital is multiplied by `1 - δ` each date, whatever the
  investment path is. After `t` dates it is `(1 - δ)^t` times the first gap.
- `deviation_tendsto` (**PROVED**): with any wear `0 < δ ≤ 1` the gap goes to
  zero. A wrong start is mended by wear plus new capital placed in the best
  proportions, at a known rate.
- `stocks_add_up` (**PROVED**): the stocks add up to all capital at every
  date, resting on `CoreSectors.parts` (`∑ g, pK N g = 1`) by name.
- `wrong_witness` (**PROVED**): yearly numbers on `CoreSectors.twoN`, whose
  best stocks are two thirds and one third of capital
  (`CoreSectors.twoN_parts`). Starting with one unit in each sector and
  capital held at two, the first sector's gap is `-(1/3) * (9/10)^t`.

## NEGATIVE

- `no_wear_NEGATIVE` (**PROVED**): with no wear and no new capital the gap
  never moves. A wrong start is not mended by time alone.
- `proportional_NEGATIVE` (**PROVED**): if each sector instead keeps its
  current share of capital, every share stays exactly where it started,
  wrong shares included. Placing new capital by current shares never mends
  the start; placing it by `pK` does.

## Limits

- **PARTIAL / OPEN**: this is the path of the stocks, not yet the complete
  loop from a wrong start. Prices, claims and votes while the stocks are out
  of proportion are not built here; in `CoreSectors` a claim on a stock pays
  one fixed part of output, which a wrong start breaks. Joining the
  transition to `CoreSectors.sector_loop`, to many goods (`CoreGoods`, where
  unlike parts and unlike baskets together are already OPEN) and to firms
  that enter and leave (`CoreFirmLives`) stays open.
- All stocks wear at one rate, as in `CoreSectors`. Unlike wear is its own
  NEGATIVE there (`CoreSectors.unlike_wear_NEGATIVE`).
