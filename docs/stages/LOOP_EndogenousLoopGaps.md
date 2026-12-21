# Loop theorem, second form: the open gaps

Module: `EndogenousLoopGaps.lean` (`formal/`). Label: **PARTIAL**.
Builds on `EndogenousLoopClosure.lean`, which is unchanged. Author: Shehzad Ahmed.

## Summary

| Item | Status |
| --- | --- |
| Retained stock sits idle without bound | Fixed. Surplus above a buffer is paid out; the stock never exceeds the buffer. |
| Dated price gap (`DatedPriceSlack`) | Closed. Equivalent to the primitive condition `PriceCapacity` when one type is uniquely most patient. |
| Stock settlement gap | Open in general. Derived from primitives on a knife edge. Off the knife edge it fails when the institution draws positive funding. |
| Restated headline (fixed capacity) | `endogenous_loop_closes_active_PARTIAL`, one named gap left (`hSettle`). |
| Capacity that grows with capital (model change) | `loop_closes_with_capacity_growth`, PROVED from primitive and event conditions, off the knife edge. |

## 1. The active stock

`activeStock P R0 B e f`: the stock starts at `R0`. Each date it receives
retention, pays the financing draw (investment less new saving) and the
institution's funding, and pays out to owners, pro rata, anything above the
buffer `B` (`payout`). Proved:

- `payout_nonneg`, `payout_eq`: the payout is `max 0 (stock before payout - B)`.
- `activeStock_le_buffer`: from `R0 <= B` the stock never exceeds `B`.
- `activeStock_le_retainedStock`: payouts only take out, so the active form
  implies the earlier stock form (`stockSettlement_of_active`).
- `goodsBalancePaid_of_legs`: goods balance with payouts counted as
  consumption, derived from the 1771 legs.
- `reinvestment_breaks_capital_law`: on any 1771 equilibrium path, an extra
  amount added to next capital must be zero. The core pins investment, so
  retained funds beyond the draw can only be paid out or held. Holding without
  bound was the weak spot; paying out is what remains.

Payouts are consumed. This is a modelling choice: the 1771 successor saves out
of dividends only. Saving out of payouts would change the share law and is not
claimed.

`old_stock_hoards`: on the earlier moving witness the earlier stock rises by at
least 4000 every date. With the payout and buffer zero, the active stock is zero
at every date (`knife_edge_witness`).

## 2. The price gap

`K_step`: on the 1771 path, next capital is aggregate patience times
`g = 1 - δ + αA` times capital.

- `priceSlack_of_capacity`: `PriceCapacity` (every type has `β g <= 1`, and
  demand at the start capital fits capacity) implies `DatedPriceSlack`.
- `capacity_of_priceSlack`: with a uniquely most patient type the converse
  holds. If that type had `β g > 1`, ownership concentrates on it (Stage 1181
  through join W1), capital grows without bound (`agg_tendsto`) and demand
  outgrows the fixed capacity (`cstar_tendsto_atTop`).
- `priceSlack_iff_capacity`: the two are equivalent.

## 3. The settlement gap

- `draw_eq`: the draw is capital times a share-weighted mean of `typeDraw`,
  numbers from primitives only.
- `saving_le_investment_of_types`: every `typeDraw >= 0` gives new saving
  within investment at every date.
- `stock_fails_when_shrinking`: if every type has `β g < 1` and the
  institution draws at least one unit each date, the stock settlement gap
  fails from every start.
- `gaps_force_knife_edge`: with a uniquely most patient type `i` and that
  funding floor, the price gap and the settlement gap together force
  `β_i g = 1` exactly.

**Research wall.** On the 1771 core with fixed compute capacity and positive
institutional funding, the loop closes only on the knife edge `β_i g = 1`.
Below it capital and retention shrink while funding does not. Above it demand
outgrows capacity. Both earlier witnesses sit on this edge. Removing the knife
edge needs a change to the core, for example capacity that grows with capital
or funding that scales with output. Neither is in the 1771 core.

On the knife edge the gap is derived from primitives:
`share_ratio_bound`, `one_sub_share_le` and `capital_floor` give a positive
capital floor from a concentrated start (`Concentrated`), and
`retainedSettlement_of_primitives` / `activeSettlement_of_primitives` give the
gap from `Concentrated`, `OnKnifeEdge`, `SavingWithinInvestment`, `Coverage`
and `FundingBound`. These are sufficient, not necessary.

## 4. Restated headline

`endogenous_loop_closes_active_PARTIAL`: from the 1771 primitives, a viable
institutional start, any named disturbances, `R0 <= B`, the primitive price
condition `hCap : PriceCapacity P` and the remaining gap
`hSettle : ActiveSettlement P R0 B x0 d`, the loop closes: every link,
institutions in K_I and the OWRV kernel, the ownership law, dated price
clearing, saving within investment, an active stock that is nonnegative and at
most `B`, nonnegative payouts, goods balance with payouts, and per-owner
financing. It reuses `endogenous_loop_closes_PARTIAL` for the shared part.

`activeSettlement_of_conclusion` and `priceSlack_of_active_conclusion`: both
hypotheses can be read back from the conclusion.

`loop_closes_on_knife_edge`: on the knife edge every hypothesis is a condition
on primitives or on the institutional events, and the same conclusion holds.

**Witness.** `knife_edge_witness`: patience 1/4 and 1/2, retained rate 1/2,
`ρ = 9/10`, funding bound 400, start stock and buffer zero. All primitive
conditions hold, the loop closes, the stock is zero at every date, and the
impatient type's share falls every date.

**NEGATIVEs** (each drops one hypothesis of the restated headline and keeps the
other):

- `active_fails_without_capacity`: capacity 1/2; settlement holds, price fails,
  conclusion fails.
- `active_fails_without_settlement`: retained rate 1/10, start stock and buffer
  10000; price condition holds, the stock is negative by date 13, conclusion
  fails.
- `active_fails_when_shrinking`: the general shrinking side of the knife edge.

## 5. Capacity that grows with capital (model change)

The knife edge comes from fixed compute capacity. The model change is one named
law, `grownCap θ K`: at a date with capital `K`, operator `j` has capacity
`θ j * K`. The 1771 core, its capital law and its share law are reused
unchanged; only the price leg reads capacity from the law
(`DatedPriceClearsGrown`).

- `cstar_le_linear`: with `α + γ <= 1`, compute demand grows at most linearly
  in capital.
- `K0_le_K`: if every type has `β g >= 1` (`NoShrink`), capital never falls
  below its start.
- `grownPriceSlack`, `grownPrice_clears`: under `CapacityGrowth` and
  `NoShrink`, the dated price clears at every date under the law.
- `retainedSettlement_of_floor`: settlement from a capital floor, here the
  start capital (`CoverageAtStart`).
- `loop_closes_with_capacity_growth` (**PROVED under the capacity law**): the
  law itself is a named hypothesis (`hLaw : CapacityLaw P θ capPath`, the dated
  capacity path is `θ` times each date's capital), and every other hypothesis
  is a condition on primitives or on the institutional events. No
  outcome-level gap is assumed, and the most patient type may sit strictly
  above the knife edge.
- `grown_witness`: patience 1/4 and 1/2, `A = 8`, full depreciation, `g = 4`.
  The most patient type has `β g = 2`; capital grows at least by 39/20 every
  date and without bound; the patient share tends to one; the loop closes.
- `loop_fails_with_frozen_capacity` (NEGATIVE, drops `hLaw` and keeps every
  other hypothesis): the same economy with the dated capacity frozen at its
  start level. The law fails from date 1, the price fails and so does the loop.
- `loop_fails_without_coverage` (NEGATIVE, drops coverage): retained rate zero;
  the stock is negative by date 26 and the loop fails.

The section 5 conditions are sufficient, not necessary. `NoShrink` asks every
type, not only the most patient one, to have `β g >= 1`.

**Not claimed.** Household optimality (1108), the kappa level (1793), the joint
fixed point (Gate D). No `sorry`, `admit`, `native_decide` or new axiom; 47
audited declarations, standard axioms only.
