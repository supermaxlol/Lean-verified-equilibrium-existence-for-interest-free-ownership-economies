# Stage 701 — ResaleMarket

Status: PARTIAL

File: [`formal/ResaleMarket.lean`](../../formal/ResaleMarket.lean). Axiom audits: 4 qualified `#print axioms` (`ResaleMarket.resale_eq`, `ResaleMarket.seller_neutral`, `ResaleMarket.resale_eq_witness`, `ResaleMarket.resale_eq_hjk_drop_NEGATIVE`); `evidence/axioms/ResaleMarket.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

A resale market for installed units (678 open item).

## Results
1. `resv_same`, `held_le`, `resale_price`: perfect substitutes have equal reservation prices.
2. `resale_eq`: no-arbitrage — if installed and new units are each held by someone, the resale price equals the new-unit price.
3. `seller_neutral`: at that price, swapping installed for new units changes no household's wealth or budget, so the no-resale loops give the same paths.

## Not claimed / OPEN
- Frictions (spreads, lemons discount).
- Installed units of different productivity.
- Existence with the installed stock as a second traded asset in Lean (redundant at p = q, argued on paper).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 710, 716, 717: resale with frictions (710), lemons (716), resale price outside the band (717).
- Installed units of different productivity, and existence with the installed stock as a second traded asset in Lean, stay OPEN.

## Update 2026-12-02 (stage 761)
Installed units of different productivity: 761 `ProductivityResale` proves `q j = a · q k` (`resale_eq_scaled`) and that
the scaled swap leaves wealth and spending unchanged (`seller_neutral_scaled`), for productivity `a > 0` that does not
depend on the state. State-dependent productivity, and existence with the installed stock as a second traded asset in
Lean, stay OPEN.

Limits (actual): `resale_eq` assumes every household satisfies `Kelly` at the common prices `hK`, identical payoff columns `hjk : ∀ s, R s j = R s k`, and positive holdings `hj : 0 < u h1 j`, `hk : 0 < u h2 k`; beliefs, payoffs, savings, prices and holdings are supplied. `seller_neutral` assumes `hjk` and equal prices `hq`. Existence with the installed stock as a second traded asset is not proved in Lean. The file header label is PARTIAL and this note already said PARTIAL; no label correction was needed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `resale_eq`. `resale_eq_witness`: one state, one household, two projects, belief `1`, savings `3`, holdings `1` each, payoff and price `3 / 2` in each column, `Kelly` checked in the proof; `resale_eq` applied by name. `resale_eq_hjk_drop_NEGATIVE`: same belief, savings and holdings with payoffs and prices `2` and `1` (wealth still `3`, so `Kelly` is retained, as are `hj` and `hk`), named hypothesis `hjk` dropped, and the prices differ. The singleton-state model checks non-vacuity of `resale_eq` and the necessity of `hjk`; it does not instantiate `seller_neutral` or any resale-market existence claim.
