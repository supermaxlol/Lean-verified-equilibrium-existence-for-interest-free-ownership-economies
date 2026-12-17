# Stage 717 — ResalePrice

Status: PARTIAL

File: [`formal/ResalePrice.lean`](../../formal/ResalePrice.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

C3: the resale price when valuations leave the band (710's open item).

## Results
1. `law_one_price`: a cost-minimising buyer of both new and installed units pays the same price: `p_inst = q` whenever new units are produced.
2. `clearing_exists`: with no new production and continuous excess demand, a clearing resale price in [0, q] exists (intermediate value theorem).
3. `clearing_unique`: it is unique if excess demand is strictly decreasing.

## Not claimed / OPEN
- Deriving continuity/monotonicity of excess demand from household problems.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 727, 734: continuity of excess demand; boundary signs.
- Nothing in this note stays OPEN.

## Batch H 600 to 899

clearing_witness_composition applies clearing_exists, clearing_unique and law_one_price at E p = 1 - p on [0, 2]. no_clearing_without_boundary_sign_NEGATIVE drops the boundary sign in the same resale model.
