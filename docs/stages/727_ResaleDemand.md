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

## Witness / NEGATIVE backfill (check-first)

Label already matches the file header: PARTIAL (no mismatch, no label upgrade).
`resale_clears_witness` applies `resale_clears` by name to one household (`Fin 1`) with value `-(x - (1 - p)) ^ 2`, capacity `1`, supply `1 / 2`, `q = 1`; optimality forces `g 0 0 = 1` and `g 0 1 = 0`, so the boundary signs hold and a clearing price exists in `Icc 0 1`.
`resale_clears_without_continuity_NEGATIVE` drops the named hypothesis `hV` (joint continuity) in the same model with the peak jumping from `1` to `0` at price `1 / 2`, strict concavity retained via `FavouriteContinuity.quad_strict`; excess demand is always `±1 / 2`, so the clearing conclusion fails despite the boundary signs.
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
