# Stage 716 — Lemons

Status: NEGATIVE

File: [`formal/Lemons.lean`](../../formal/Lemons.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

C2: resale with privately known unit quality (710's open item).

## Results
1. `trade_needs_gains`: if sellers sell only units worth less to them than the net price `(1 − f)p`, and buyers pay `g` times the average quality offered, trade at a positive price needs `g(1 − f) > 1`.
2. `unravel`: with no gains from trade (`0 ≤ g ≤ 1`) and any friction `f ≥ 0`, no positive-price trade exists: the market unravels.

## Not claimed / OPEN
- Lemons resale inside the loops; `g ≥ 0` is needed (the statement is false for `g < 0`).

## Update 2026-12-02 (stage 760)
Lemons inside the loops: 760 `LemonsLoop.lemons_loop` proves that with `g(1 − f) ≤ 1` at every date nothing is resold and
the loop is 678's unique no-resale path. `no_trade` sharpens `unravel` to `g(1 − f) ≤ 1`, and `one_unit_trades` shows the
condition is exact. Still OPEN: the loop with active lemons resale (`g(1 − f) > 1`).
