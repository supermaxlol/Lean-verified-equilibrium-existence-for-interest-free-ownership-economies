# Firms, free entry and several sectors at the prices of the complete core

Module: `CoreFirms.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The complete core has one production side: output `A K^α L^(1-α-γ) C^γ`, with
compute rationed at capacity. The older capstones name three things they lack:
a firm that chooses its inputs, entry and exit, and several sectors. All three
follow from the core's own prices. No new equilibrium is needed.

## Results

- `no_profit` (**PROVED**): at a node of the core, let a firm of any size hire any
  capital, labour and compute at the prices in force, each paid its part of
  output. Its output is at most its costs. The core's own inputs make output equal
  to costs. So the plan in force is a best choice for a firm that takes prices as
  given, incumbents earn nothing beyond the inputs, and no entrant earns more.
- `entry_cost_keeps_out` (**PROVED**): with any cost of entry above zero, every
  entrant loses. Without one an entrant at best breaks even, so how many firms
  there are is not decided, and does not matter for the economy.
- `sectors_add_up` (**PROVED**): let sectors with unlike input shares make goods
  that final output needs in fixed value shares. The best division of capital,
  labour and compute gives the core's production function, with input shares that
  are averages. So the core covers such an economy as it stands.
- `core_no_profit` (**PROVED**): `no_profit` read at a node of the core.

## Witness and NEGATIVE

- `entry_witness`: numbers for a firm that breaks even and an entrant that loses.
- `wrong_price_NEGATIVE`: with compute sold below its clearing price, a firm makes a
  profit without bound. So the price above unit cost is needed.
- `equal_split_NEGATIVE`: sectors that get equal parts of each input make less.

## Limits

- Returns to scale are constant. With a fixed cost, or a least size, this does not
  hold; `EndogenousEntryScale` has the case where no price-taking equilibrium
  exists.
- Sectors are joined by fixed value shares. Other ways of joining them are open.
- Firms take prices as given and hold no market power.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1758 R9 and 1781 R9: firms that choose inputs, entry and exit.
- 1758 R10 and 1781 R10: several sectors.

The older statements and their labels are unchanged. This result stands beside them.
