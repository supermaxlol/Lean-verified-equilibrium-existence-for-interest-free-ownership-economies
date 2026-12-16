# Stage 701 — ResaleMarket

Status: PARTIAL

File: [`formal/ResaleMarket.lean`](../../formal/ResaleMarket.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 3 linter warnings, not errors).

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
