# Stage 731 — ResaleUnique

Status: PARTIAL

File: [`formal/ResaleUnique.lean`](../../formal/ResaleUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 1 linter warning, not errors).

Covers uniqueness for 727. With quasilinear households, b·g falls with price whatever the sign of b
(`share_anti`, revealed preference). If outside supply rises strictly, excess demand falls strictly
(`excess_anti`), so exactly one clearing price exists (`resale_unique`).

## OPEN
- The boundary signs are assumed.
- Without a strictly rising outside supply, the clearing set is only an interval.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 734: boundary signs derived.
- Without strictly rising outside supply the clearing set is an interval; that is a fact, not a gap.

## Witness / NEGATIVE backfill (check-first)

Label aligned to the file header: PARTIAL (this note already said PARTIAL; no mismatch, no label upgrade).
`resale_unique_witness` applies `resale_unique` by name to one household with value `-(x - 10) ^ 2`, capacity `1`, outside supply `sup p = p`, `q = 1`, and checks the cap `x = 1` maximises the objective at every price in `Icc 0 1`, so the boundary-sign antecedent is realised at the optimal share.
`resale_unique_without_strict_supply_NEGATIVE` drops the named hypothesis `hsm : StrictMono sup` in the same model with flat supply `sup p = 1`; the optimal share is still the cap, excess demand is `0` at every price in `Icc 0 1`, and both `p = 0` and `p = 1` clear, so uniqueness fails (exhibited at the concrete optimal share, since the headline conclusion does not tie its existential `g` to optimality).
Added this round; no CI compile or axiom-audit output for these new declarations is in evidence yet (the qualified `#print axioms` audits for both are in the file, their output is not yet in evidence).
