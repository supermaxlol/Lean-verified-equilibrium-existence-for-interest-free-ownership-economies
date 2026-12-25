# The core with a network of sectors and a named stock of capital in each

Module: `CoreSectors.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Each sector has its own stock of capital, its own labour and compute, and uses goods of
other sectors. Each household owns a part of each stock. The core says only that all
claims add up to all capital. This file says which stock each claim is on, and what
happens to it.

## PROVED

- `gross_made`, `gross_used`, `final_gross`: what every sector makes and uses, and what
  comes out as the final good. All together it is the core's technology.
- `split_best`: no other split of capital, labour, compute and goods makes more.
- `no_sector_profit`: no firm of any size in any sector makes a profit.
- `sector_node`: at a node of the core each stock is owned in full by named households. It
  rolls on as the old stock less its wear and the new capital put there. New claims on a
  stock equal its new capital. Wear falls on the owners of that stock, by share. After a
  failed repair nobody takes up new claims on any stock.
- `separate_claims`: a household that may hold any claims on the stocks it likes can do no
  better than hold them in the stocks' own proportions.
- `sector_loop`: the complete loop with no last date and all of this at every node.
- `sector_witness`: yearly numbers, two unlike sectors, real cuts and a closure.
- `price_moves`: prices of the sectors' goods move with capital.

## Why stocks can stay where they were put

A sector spends fixed parts of its sales on capital, labour, compute and goods. So the
best stocks are the same parts of capital at every date (`pK`). The stock a sector needs
at the next date is known today, whatever the shock, and no stock has to move.

## NEGATIVE

- `unlike_wear_NEGATIVE`: let one stock wear faster, with everything else as it is. Then
  no plan that holds both stocks is best, and the pool's split is not what owners would
  choose.

## Limits

- All stocks wear at one rate. Stocks with unlike wear need another split, which moves with
  capital, and a claim on capital that no longer pays one fixed part of output. OPEN.
- The first stocks are already in the best proportions (a stock is `pK` times the first
  capital). An economy that starts with its capital in the wrong sectors is not covered.
- No shock hits one stock alone. Losses in this file are wear, and the levy.
- When people eat capital, all stocks shrink by the same part. A stock that is not wanted
  turns back into the final good at par.
- All sectors' goods go into one final good. Unlike baskets are in `CoreGoods`.
- There is no price between claims on two stocks: they return the same, so it is one.
- Sectors spend fixed parts of sales on inputs, and hours are fixed.
- No sector enters or leaves.
