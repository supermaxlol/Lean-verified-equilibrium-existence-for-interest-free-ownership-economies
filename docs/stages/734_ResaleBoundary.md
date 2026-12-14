# 734 ResaleBoundary (D3: 717 boundary signs)

Status: PROVED

File: [`formal/ResaleBoundary.lean`](../../formal/ResaleBoundary.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

- `zero_of_antitone`: a strictly concave use value that does not rise as the unit is sold has its best holding at 0.
- `resale_regimes`: if sellers' (b_k < 0) use values are antitone and outside supply is zero at price 0 and strictly
  rising, then `E(0) ≥ 0` is DERIVED (no longer assumed), and exactly one of two regimes holds:
  (a) a unique clearing resale price in `[0, q]` (no new production), or
  (b) `E(q) > 0`: buyers still want units at the new-unit price, so new units are produced and the resale price
      equals `q` (717 (a)).
So `E(q) ≤ 0` is not an assumption to derive but the definition of the no-new-production regime; the dichotomy
covers both cases. Nothing in D3 stays OPEN.
