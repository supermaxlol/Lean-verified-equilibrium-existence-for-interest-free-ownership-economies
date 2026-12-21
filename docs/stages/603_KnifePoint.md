# Stage 603 — KnifePoint

Status: PARTIAL

File: [`formal/KnifePoint.lean`](../../formal/KnifePoint.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 5 linter warnings, not errors).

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

## Witness and NEGATIVE

Witness: `hits_zero_witness` (added in this round; none was present).
The skip-free lattice path `0, 1, 0, 0, …` on `h = 1`; `hits_zero`
is applied by name and crossing to `S 2 = 0` hits zero at some
`1 < n ≤ 2`.

NEGATIVE: `hits_zero_hstep_drop_NEGATIVE` (added in this round).
The same start and `S 1 = 1`, but the path falls to `S 2 = -1`,
dropping the named hypothesis `hstep` (the step at `i = 1` is
`-2`, below `-1`); `hh`, `h0`, `ha` are retained. The conclusion
fails: the only `n` with `1 < n ≤ 2` is `2` and `S 2 ≠ 0`, so a
two-step fall jumps over zero.

Limits: the witness instantiates the deterministic core
`hits_zero`, not the almost-sure `ae_point` (no probability space
is exhibited), and the NEGATIVE drops `hstep` for `hits_zero`,
not for `ae_point` or `no_return`. Status remains PARTIAL as in
the file header; the OPEN items and their later closures above are
unchanged. The audit count above is the actual 6 `#print axioms`
declarations (4 before this round, plus the two added here).
