# Stage 596 — WealthSplit

Status: PROVED

File: [`formal/WealthSplit.lean`](../../formal/WealthSplit.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 7 linter warnings, not errors).

Extends stage 595 to many log households with different wealth w_i (common beliefs). Final wealth scales:
wealth(w, b) = (w/W)·wealth(W, b/(w/W)), and log(λx) = log λ + log x, so the representative optimum (stage 595
`optimal`) transfers: holding the share w/W of every project is optimal, and the shares sum to one, so all markets clear
at the stage 595 prices. Covariance pricing and the aggregate discount carry over unchanged.

Still OPEN: households with different beliefs over correlated projects (incomplete markets), CRRA.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 599, 602: pricing part (incomplete markets with different beliefs still OPEN).
- Whatever the list does not cover stays OPEN.
