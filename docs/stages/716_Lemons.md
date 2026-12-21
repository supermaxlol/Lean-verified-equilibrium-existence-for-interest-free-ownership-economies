# Stage 716 — Lemons

Status: PARTIAL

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

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said NEGATIVE; mismatch flagged, no label upgrade).
`trade_witness` applies `trade_needs_gains` by name in a one-unit model (quality `1 / 2`, weight `1`, `p = 1`, `f = 0`, `g = 2`).
`trade_without_nonneg_g_NEGATIVE` drops the named hypothesis `hg0 : 0 ≤ g` in the same model (`g = -1`, quality `-1`): the seller condition and pooling price equation still hold, but `1 < g(1 - f)` fails.
Added this round and not yet compiled; the qualified `#print axioms` audits for both new declarations are in the file but their output is not yet in evidence.
