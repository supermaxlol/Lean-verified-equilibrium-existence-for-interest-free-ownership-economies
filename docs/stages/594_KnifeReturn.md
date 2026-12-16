# Stage 594: KnifeReturn (knife-edge recurrence at the step scale)

Status: PROVED

File: [`formal/KnifeReturn.lean`](../../formal/KnifeReturn.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx; 7 linter warnings, not errors).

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
