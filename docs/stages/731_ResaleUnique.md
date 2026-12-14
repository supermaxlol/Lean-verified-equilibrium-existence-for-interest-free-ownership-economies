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
