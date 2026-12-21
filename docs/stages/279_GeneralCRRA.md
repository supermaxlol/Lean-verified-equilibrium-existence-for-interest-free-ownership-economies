# Stage 279 — Every constant-relative-risk-aversion utility

Status: PROVED

Lean 4.35 / Mathlib, 9 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. The stage-268 source is inlined.

Setting: exponent `p < 1`, `p ≠ 0` (relative risk aversion `1 - p`), felicity
`u c = 1 / p * c ^ p`, marginal utility `m y = y ^ (p - 1)`, `h w = w ^ (p - 1)`.

- `bernoulli_neg`, `bernoulli_neg_strict`, `bernoulli_pos` — Bernoulli inequalities for
  real powers.
- `crra_supergradient` — `1 / p * a ^ p ≤ 1 / p * b ^ p + b ^ (p - 1) * (a - b)` for
  positive `a`, `b`.
- `crra_strict_supergradient` — strict for `a ≠ b` when `p < 0`.
- `crra_homogeneous` — `(w * y) ^ (p - 1) = w ^ (p - 1) * y ^ (p - 1)`.
- `crra_ownership_equilibrium` — the stage-268 equilibrium for every such `p`: state
  prices `π s * Y s ^ (p - 1)`, each household holds a share of output and that share is
  optimal on its budget set.

Reading: the pure-ownership equilibrium is not special to log utility. With stage 266
(`p = 0`) it covers the whole CRRA class.

Limits: common risk aversion and common beliefs across households; one date. The strict
inequality for `0 < p < 1` is in stage 281.

Four tests: `witness_crra_ownership_equilibrium` constructs exponent
p = -1, probabilities 1/2, 1/2, output 2, 4 and endowments
![![1, 1], ![1, 3]] summing to output in each state, satisfying every
hypothesis, then applies the headline.
`crra_ownership_equilibrium_NEGATIVE` drops the named hypothesis `hω`
(endowments sum to output): endowments ![![1, 1], ![1, 1]] sum to 2, not 4,
in the second state, and no shares summing to one clear that state.
Composition with earlier stages remains OPEN: the stage-268 source is
inlined and this module does not import the stage-268 module. Hollow test:
the shares are constructed and optimality is derived by the inlined
stage-268 theorem, not supplied. No statement changed.
