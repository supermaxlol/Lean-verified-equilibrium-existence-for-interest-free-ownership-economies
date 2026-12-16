# Stage 727 — ResaleDemand

Status: PARTIAL

File: [`formal/ResaleDemand.lean`](../../formal/ResaleDemand.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

Covers 717's open item. Continuity of excess demand is now derived: each household's trade share maximises a
continuous value that is strictly concave in the share, so it is unique and continuous in price (FavouriteContinuity).
`resale_clears` then gives a clearing price in [0,q], provided the boundary signs hold.

## OPEN
- The boundary signs E(0) ≥ 0 ≥ E(q) are assumed.
- Uniqueness needs excess demand to fall strictly in price (monotone comparative statics). This is not derived.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 731, 734: uniqueness given strictly rising outside supply (731); boundary signs (734).
- Nothing in this note stays OPEN.
