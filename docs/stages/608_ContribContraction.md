# Stage 608: with every household contributing, shares forget their start

Status: PARTIAL

Scope check: Title says shares forget their start, but forgetting and the stationary law are paper only in this stage. The claims below are limited to what the Lean states.


File: [`formal/ContribContraction.lean`](../../formal/ContribContraction.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors). Witness/NEGATIVE backfill below adds 2 further `#print axioms` lines (5 in source); those two audits and any new linter warnings are pending CI verification, not yet clean.

It imports stage 531
`ShareDynamics`.

When shares sum to one, `x·g + e = (diag g + e 1ᵀ) x`. So the stage-531 step is the projective action of a matrix with
every entry positive once every `e h > 0`.

* `bounds_one`: for two share vectors, the coordinate ratios `r_h = x_h/y_h` straddle one.
* `ratio_affine`: `(g x_h + e_h)/(g y_h + e_h) = 1 + θ_h (r_h − 1)`, where `θ_h = g y_h/(g y_h + e_h)`.
* `theta_le`: `θ_h ≤ θ̄ = G/(G + ε) < 1` when returns satisfy `g ≤ G` and contributions satisfy `e ≥ ε > 0`.
* `osc_shrink`, `contract`: after one step, every ratio of ratios is at most `(1 + θ̄(M − 1))/(1 − θ̄(1 − m))`, which is at
  most `M/m`, and strictly less unless the two vectors are equal. The ratio oscillation (the exponential of the Hilbert
  projective distance) never rises, and while the paths differ it strictly falls.

**On paper.**
1. By stage 607's floor, after one step every ratio lies in `[φ, 1/φ]`.
2. On that compact range the one-step factor is uniform, `log osc' ≤ κ log osc` with `κ < 1`. Near the diagonal,
   `κ ≈ θ̄`.
3. Hence two share paths driven by the same returns converge exponentially, on every path.
4. With i.i.d. returns from a finite law, the shares form an iterated system of uniform contractions. By the classical
   theorem (Diaconis–Freedman 1999, "Iterated random functions", SIAM Review 41), this system has a unique stationary
   law, and the law of the shares converges to it from every start.

Together with stages 605 and 607, this settles share dynamics under i.i.d. returns:
* with no contributions, shares concentrate on the households with the largest expected log return;
* a household that never contributes vanishes;
* if everyone contributes, the shares settle into a unique stationary law that does not depend on the start.

Still OPEN: a Lean formalization of the stationary law (Mathlib has no iterated-random-function theorem); mixed
cases where some households contribute only sometimes; and returns that are not i.i.d.

**Update 2026-11-30:** stage 611 `ShareForgetting` sharpens (iii) to a uniform linear contraction `R' − 1 ≤ θ̄(R − 1)`.
This removes the need for 607's floor and the compactness step, and gives geometric forgetting on every path, for any
return process.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 618, 620, 640: stationary law (Letac principle, dependent stationary law).
- Nothing in this note stays OPEN.

## Witness and NEGATIVE (backfill)

* `contract_witness`: two households, `x = ![3/4, 1/4]`, `y = ![1/4, 3/4]` (`m = 1/3`, `M = 3`),
  `g = e = ![1, 1]`, `G = ε = 1`. `contract` applied by name gives the bound `3`, and the ratio of
  ratios after one step is exactly `49/25` (down from `9`).
* `contract_he_drop_NEGATIVE`: same model with `e = ![0, 0]`, dropping `he : ∀ h, ε ≤ e h` (all other
  hypotheses retained in the statement). Shares do not move, the ratio of ratios stays `9 > 3`, so the
  conclusion fails: positive contributions are essential for the one-step bound as stated.

Limits: the witness is one step of `contract` only. It does not witness forgetting, the uniform `κ`, or
the stationary law; those remain as described above (later stages 611/618/620/640). Label stays PARTIAL.
Audit count in source: 5 `#print axioms` lines (3 previously clean, 2 new pending CI).
