# Stage 265 — A competitive equilibrium allocation lies in the core

Status: PROVED

Lean 4.35 / Mathlib, 6 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: exchange economy with finitely many households and goods, prices `p ≥ 0`, each
`x i` optimal in `{x ≥ 0 | p · x ≤ p · ω i}`. Utilities are semi-strictly quasi-concave
and non-satiated.

- `cost_strict` — a strictly preferred bundle costs strictly more than the endowment.
- `cost_weak` — a weakly preferred bundle costs at least the endowment.
- `not_blocked` — no coalition can reallocate its own endowments so that every member is
  at least as well off and one member strictly better off.
- `pareto_efficient` — the grand-coalition case.

Limits: exchange only; coalitions have no production. The converse (core convergence in
large economies) is not proved.

Four tests (fix brief section 1). Witness: `witness_not_blocked` on two
households and two goods with common linear utility `x 0 + x 1`,
endowments `![2, 1]` and `![1, 2]`, prices `![1 / 2, 1 / 2]`, the
allocation equal to the endowments and the grand coalition reallocating
to the swapped bundles; every hypothesis is checked and the headline
applied. NEGATIVE: `not_blocked_NEGATIVE` drops the named hypothesis
`hopt` with the same utilities, endowments and prices but allocation
`x i = ![1, 1]`; every other hypothesis holds for reallocation to the
endowments, yet household `0` is strictly better off. Composition: the
headline is proved inside the file from `cost_weak` and `cost_strict`;
the file is Mathlib-only and does not import stage 261, so cross-stage
composition is not claimed. Hollow: the no-blocking conclusion is
derived from optimality and prices, not supplied.
