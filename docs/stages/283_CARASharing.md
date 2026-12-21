# Stage 283 — Heterogeneous risk tolerance under exponential (CARA) utility

Status: PARTIAL

Lean 4.35 + Mathlib. 5 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: finite states, common beliefs `π`, output `Y s`. Household felicity `-τ * exp (-c / τ)` with its own risk tolerance `τ > 0`; total tolerance `T`. Prices `π s * exp (-(Y s) / T)`.

- `cara_supergradient`: the exponential felicity lies below its tangent lines.
- `cara_optimal`: the bundle `τ / T * Y s + k` (share of output equal to the household's share of total risk tolerance, plus a constant) is optimal at these prices.
- `cara_clears`: with constants summing to zero and tolerance shares summing to one, the bundles use exactly output.

Reading: with different risk tolerances, households still hold a share of output, set by relative risk tolerance, plus a riskless transfer; the transfers net to zero.

Limits: CARA only; constants `k` are taken as given rather than solved from budgets; consumption may be negative under CARA, as usual for this felicity.

Four tests: `witness_cara_optimal` constructs probabilities 1/2, 1/2,
output 2, 4, tolerance 1, total tolerance 2, constant 0 and the CARA bundle
![1, 2] as rival, satisfying every hypothesis, then applies the headline.
`cara_optimal_NEGATIVE` drops the named budget hypothesis in the same model:
the whole-output bundle ![2, 4] gives strictly higher expected felicity, so
optimality fails. Composition with earlier stages remains OPEN: this module
is Mathlib-only. No statement changed.
