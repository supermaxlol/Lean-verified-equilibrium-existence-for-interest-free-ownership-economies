# Stage 396: path uniqueness with two patience levels, every γ > 1, every horizon

Status: PROVED

Lean 4.35 + Mathlib. 8 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/PathUniquenessTwoClass.lean`](../../formal/PathUniquenessTwoClass.lean).

## What is proved

`unique_noissuance_two`: no issuance (`g = 0`), every household's patience is one of two values
`bL ≤ bU` (any number of households at each value, any weights `π_h ≥ 0`). For **every γ > 1** and
**every horizon N**, any two equilibria with positive returns coincide at every date. Stage 394
needed `(γ − 1)·tanh(Δ/4) < 1`; here there is no restriction on γ or on the spread.

## How

No contraction and no determinants. For two fixed points, `X = ρ' − ρ` and `E = G' − G` satisfy
the backward secant recursion `E_t − w_t X_t = E_{t+1} + ρ'_t u_t`, and `E_t − w_t X_t` has the
sign of `X_t` (convexity of `x^p`, `key`). Signs propagate backwards (`back_nonneg`), one sign
change of `u` gives at most one of `X` (`dc_prop`), and a case analysis on the two class
valuations forces `X = 0` (`core`).

## Limits (stated honestly)

* Two patience values only. **Superseded by stage 397** (any profile), which reuses this file's
  `Rec`, `key`, `Tc_step` and `Tc_end`.
* `g = 0` only. Uniqueness only; existence is stage 364. Positive returns are assumed of both equilibria.
