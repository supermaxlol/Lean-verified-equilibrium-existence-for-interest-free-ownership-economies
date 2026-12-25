# The core with goods that differ and households that want different baskets

Module: `CoreGoods.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Goods use each other up in fixed amounts (`A`), and capital, labour and compute add
value to each. Every sector adds its value with the core's technology. Households have
their own tastes over goods. Capital, compute, running compute and administration are
made of their own baskets of goods.

## PROVED

- `price_eq`, `gross_ok`: prices cover inputs and value added. Any final use that is
  not negative is made, and value added is the value of final use. They rest on
  `HawkinsSimon`.
- `basket_ok`, `basket_best`: the best basket for a household's tastes.
- `goods_node`: at a node of the core, every good is used up by named uses, the sectors'
  capital, labour and compute add up to the economy's, no firm of any size makes a
  profit, and each household has its best basket. It rests on
  `CoreFirms.core_no_profit` and `NodeLinks.goods`.
- `basket_eq`: plans and votes stand when they are made in baskets of goods.
- `lean_part`: the number `s < 1` that `Mix` needs, found from the core's band before
  any goods are named.
- `goods_loop`: the complete loop with no last date, with all of this at every node.
- `goods_witness`: yearly numbers, unlike households, and a cut that closes financing.
  Old capital is not kept up there (`closed_shrinks`), and `Mix` still holds.

## NEGATIVE

- `last_date_NEGATIVE`: drop `Mix`. Then old capital turns back into goods nobody eats, and
  no gross output serves the plans.
- `CoreSectors.price_moves`: with unlike parts of capital in the sectors, prices move
  with capital. So the one list of prices here needs the sectors' like technology.

## Limits

- All capital is one basket that moves freely between sectors from one date to the
  next. A sector's stock is only an account of its part. Stocks that stay where they
  were put are in `CoreSectors`, for goods that all go into one final good.
- Capital, labour and compute have the same parts in every sector's value added.
- Unlike parts AND unlike baskets together are OPEN. The price of a household's basket then
  moves with capital, and the core has one utility for all nodes.
- `Mix` asks every household to spend at least the part `s` on the goods of capital, at
  their worth in the basket. It is enough and not shown to be needed.
- Tastes are Cobb-Douglas, inputs are used in fixed amounts, and hours are fixed.
- The levy, the rent and claims are counted in units of value added.
