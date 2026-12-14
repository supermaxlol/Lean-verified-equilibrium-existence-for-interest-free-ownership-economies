# Stage 710 — ResaleFriction

Status: PROVED

File: [`formal/ResaleFriction.lean`](../../formal/ResaleFriction.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 4 linter warnings, not errors).

701's open item: resale with frictions (seller receives (1−f) of the price).

## Results
1. `churn_cost`, `churn_strict`: selling installed and rebuying new keeps state wealth but costs f·q·x > 0, so resale is no longer outcome-neutral and no household churns.
2. `band_iff`: no marginal trade gains iff (1−f)q ≤ r ≤ q, where r is the holder's marginal value: an inaction band.
3. `band_collapse`: f = 0 gives r = q (701). `band_wide`: width f·q > 0.

Paths on which every holder's marginal value stays in its band have no resale, so they equal the no-resale loops of 678–702.

## Not claimed / OPEN
- Equilibrium resale price when valuations leave the band (second clearing condition).
- Lemons (privately known unit quality).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 716, 717: lemons; resale price outside the band.
- Nothing in this note stays OPEN.
