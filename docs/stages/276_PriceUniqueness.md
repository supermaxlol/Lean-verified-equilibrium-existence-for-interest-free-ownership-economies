# Stage 276 — The ownership state prices are the only supporting prices

Status: PROVED

Lean 4.35 / Mathlib, 4 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: states `S`, weights `π`, a felicity `u` differentiable on the positive reals
with derivative `m`, strictly positive prices `p`.

- `foc` — if a strictly positive bundle `x` is optimal among strictly positive bundles
  costing no more than itself, then `π s * m (x s) / p s` is the same in every state.
- `price_proportional` — if the optimal bundle is a share `w * Y s` of output and
  `m (w * y) = h w * m y` with `h w ≠ 0`, then
  `p s * (π t * m (Y t)) = p t * (π s * m (Y s))` for all states `s`, `t`.

Reading: in any equilibrium where a household holds a share of output, prices are
proportional to `π s * m (Y s)`, the prices of stages 266 and 268. Supporting prices are
unique up to scale.

Limits: differentiable felicity, interior bundle, one date, finitely many states.

Four tests: `witness_price_proportional` constructs log utility,
probabilities 1/2, 1/2, output 2, 4, share 1/2 and prices ![1/4, 1/8],
with optimality of the share bundle proved from the log supergradient
inequality, then applies the headline. `price_proportional_NEGATIVE`
drops the named hypothesis `hu` (m is the derivative of u): with the wrong
marginal utility m = h = 1 every other hypothesis holds, including
optimality, but proportionality fails. Composition with earlier stages
remains OPEN: this module is Mathlib-only and imports no earlier stage.
Hollow test: proportionality is derived from the first-order condition,
not supplied. No statement changed.
