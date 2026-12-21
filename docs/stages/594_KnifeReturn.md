# Stage 594: KnifeReturn (knife-edge recurrence at the step scale)

Status: PROVED

File: [`formal/KnifeReturn.lean`](../../formal/KnifeReturn.lean). Status: previously **compiled** (full compile against the repository imports: 0 errors, no sorryAx; 7 linter warnings, not errors); with the witness and NEGATIVE below there are now 10 `#print axioms` audits, pending a compile verdict for the two new declarations in this round.

Setting: iid periods on a finite state space, one-period log ratio f with E f = 0 (the knife edge, stage 557),
and some state s with f(s) ≠ 0 and positive probability.

1. S_n = sum_{i<n} f(omega_i) is a martingale for the past-periods filtration (independence + mean zero;
   Mathlib `condExp_indep_eq`, `martingale_of_condExp_sub_eq_zero_nat`).
2. Steps are bounded, so a.s. S is bounded above iff bounded below
   (Mathlib `Martingale.bddAbove_range_iff_bddBelow_range`). Stage 592 says S is a.s. unbounded,
   so a.s. S is unbounded above and unbounded below.
3. Deterministic: then after every date S exceeds every level and falls below every level; crossing from
   positive to non-positive with steps at most c lands in [-c, c].
4. `ae_returns`: a.s. both households lead by arbitrarily large factors infinitely often, and the log ratio
   returns to within c (one period's maximal move) of its start infinitely often.

Still OPEN: exact point recurrence / arbitrarily small windows (needs lattice or Chung–Fuchs).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 603, 604, 617: exact return / small windows.
- Nothing in this note stays OPEN.

## Witness and NEGATIVE

Witness: `ae_returns_witness`.
The fair-coin model of stage 563 (`KnifeSpread.witnessμ`,
`KnifeSpread.witnessω`), one-period log ratio `f = ![-1, 1]`, state
`s = 1` of probability `1 / 2`, step bound `c = 1`.
Every headline hypothesis (`hm`, `hind`, `hid`, `h0`, `hfs`, `hps`,
`hc`) is checked, and `ae_returns` is applied by name: almost every
path exceeds every level and falls below every level after every
date, and returns to within `1` of its start after every date.

NEGATIVE: `ae_returns_hind_drop_NEGATIVE`.
The same model with perfectly correlated periods `KnifeSpread.corrω`,
dropping the named hypothesis `hind : iIndepFun ω μ`; `hm`, `hid`,
`h0`, `hfs`, `hps` and `hc` are retained, and independence indeed
fails (a block of two `1`s has probability `1 / 2`, not
`(1 / 2) ^ 2`).
On every path the partial sum at date `n` has absolute value `n`, so
after date `2` it never returns to within `1` of its start and the
conclusion is false.

Limits: `f = ![-1, 1]` is the symmetric two-point case and the return
window is the full step bound `c = 1`, not a small window; the
NEGATIVE is the extreme of perfect correlation, not a weakly
dependent case. Exact point recurrence stays as stated above.
