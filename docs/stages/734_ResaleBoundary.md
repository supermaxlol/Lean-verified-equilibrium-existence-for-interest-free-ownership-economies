# 734 ResaleBoundary (D3: 717 boundary signs)

Status: PARTIAL

File: [`formal/ResaleBoundary.lean`](../../formal/ResaleBoundary.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

- `zero_of_antitone`: a strictly concave use value that does not rise as the unit is sold has its best holding at 0.
- `resale_regimes`: if sellers' (b_k < 0) use values are antitone and outside supply is zero at price 0 and strictly
  rising, then `E(0) ≥ 0` is DERIVED (no longer assumed), and exactly one of two regimes holds:
  (a) a unique clearing resale price in `[0, q]` (no new production), or
  (b) `E(q) > 0`: buyers still want units at the new-unit price, so new units are produced and the resale price
      equals `q` (717 (a)).
So `E(q) ≤ 0` is not an assumption to derive but the definition of the no-new-production regime; the dichotomy
covers both cases. Nothing in D3 stays OPEN.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note previously said PROVED; mismatch flagged, no label upgrade).
`resale_regimes_witness` applies `resale_regimes` by name to one seller with value `-(x ^ 2)` (antitone on `Icc 0 1`), capacity `-1`, outside supply `sup p = p`, `q = 1`: excess demand at price `0` is nonnegative, derived, and the two-regime dichotomy holds.
`resale_regimes_without_antitone_seller_NEGATIVE` drops the named hypothesis `hsell` (seller value antitone) in the same model with value `-(x - 1) ^ 2`, which rises on `Icc 0 1` (strict concavity retained); at price `0` the seller optimally sells the whole unit and excess demand is `-1 < 0`, so the derived sign fails (exhibited at the concrete optimal share, since the headline conclusion does not tie its existential `g` to optimality).
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
