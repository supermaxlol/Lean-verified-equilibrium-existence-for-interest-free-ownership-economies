# Stage 274 — Power utility with relative risk aversion 2 and 1/2

Status: PROVED

Lean 4.35 / Mathlib, 8 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. The stage-268 source is inlined.

Setting: stage 268 (homothetic ownership equilibrium), which asks for a felicity `u`, a
positive marginal utility `m` with the supergradient inequality, and a homogeneity
function `h`.

- `inv_supergradient`, `inv_strict_supergradient`, `inv_homogeneous` — `u c = -(1 / c)`,
  `m y = 1 / y ^ 2`, `h w = 1 / w ^ 2` (relative risk aversion 2).
- `sqrt_supergradient`, `sqrt_homogeneous` — the square-root felicity (relative risk
  aversion 1/2).
- `crra2_ownership_equilibrium` — the stage-268 ownership equilibrium with
  `u c = -(1 / c)`: state prices `π s / Y s ^ 2`, every household holds a share of output.

Limits: two exponents only; the general case is stage 279. One date, finitely many states.

Four tests: `witness_crra2_ownership_equilibrium` constructs probabilities
1/2, 1/2, output 2, 4 and endowments ![![1, 1], ![1, 3]] summing to output
in each state, satisfying every hypothesis, then applies the headline.
`crra2_ownership_equilibrium_NEGATIVE` drops the named hypothesis `hω`
(endowments sum to output): endowments ![![1, 1], ![1, 1]] sum to 2, not 4,
in the second state, and no shares summing to one clear that state.
Composition with earlier stages remains OPEN: the stage-268 source is
inlined and this module does not import the stage-268 module. Hollow test:
the shares are constructed and optimality is derived by the inlined
stage-268 theorem, not supplied. No statement changed.
