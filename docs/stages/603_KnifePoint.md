# Stage 603 — KnifePoint

Status: PARTIAL

File: [`formal/KnifePoint.lean`](../../formal/KnifePoint.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 5 linter warnings, not errors).

Exact return of the knife-edge log wealth ratio (left OPEN by 594), settled in two cases.
(i) Skip-free lattice: every one-period move is k·h with integer k ≥ −1, h > 0. Deterministic `hits_zero`: a lattice
path going from positive to non-positive and falling at most h per step hits zero. With 594's `ae_unbdd`
(a.s. unbounded above and below), `ae_point`: a.s. the ratio returns exactly to its start infinitely often.
(ii) Incommensurate moves (no nonzero nonnegative integer combination is zero): `no_return`, the ratio never returns
exactly after date zero, on every path. (iii) `sqrt_two_mean`, `sqrt_two_example`: moves 1 and −√2 with
probabilities √2/(1+√2), 1/(1+√2) are a mean-zero knife edge with no exact return.

Exact point recurrence is therefore not a property of the knife edge alone.
Still OPEN: lattice moves that can fall by more than one step (1-D Pólya recurrence, not in Mathlib); arbitrarily
small windows in the incommensurate case (Chung–Fuchs).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 604, 617: moves falling by more than one step.
- Nothing in this note stays OPEN.
