# Stage 599 — CRRASplit

Status: PROVED

File: [`formal/CRRASplit.lean`](../../formal/CRRASplit.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx).

Stage 598 with households of any wealth (same γ, same beliefs). Final wealth scales (596 `scale`) and
(λx)^e/e = λ^e·x^e/e with λ^e > 0, so expected utility of household w at holding b equals λ^e times the representative
utility at b/λ; the representative optimum (598 `optimal`) gives that the wealth share w/W of every project is optimal.
Shares sum to one (596 `split_clears`): all markets clear at the 598 prices.

Still OPEN: different γ across households; different beliefs with incomplete markets.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 602: pricing part.
- Whatever the list does not cover stays OPEN.
