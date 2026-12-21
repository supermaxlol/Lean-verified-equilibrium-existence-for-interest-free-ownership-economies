# Stage 254 — Production equilibrium with convex-valued demand and supply

Status: PARTIAL

Lean 4.35 / Mathlib + `GEOverlap`, 5 audited declarations, all
`[propext, Classical.choice, Quot.sound]`. The stage-242 source is inlined.

Setting: `CorrProductionEconomy` — a demand correspondence `Z` and a supply correspondence
`Y`, each non-empty, convex-valued, with closed graph and values in a compact convex set,
and Walras' law for every pair of selections at simplex prices.

- `SetValuedGND.setValued_gnd` — the set-valued Gale–Nikaido–Debreu theorem (re-audited).
- `CorrProductionEconomy.net_closed` — the difference correspondence `Z p - Y p` has a
  closed graph.
- `CorrProductionEconomy.equilibrium_exists` — some simplex price `p`, `x ∈ Z p` and
  `y ∈ Y p` satisfy `x s ≤ y s` in every good.

Limits: the correspondences and their properties are hypotheses here. Stage 260 derives
them from utilities, endowments and a production set.

Four tests (fix brief section 1). Witness: `witness_equilibrium_exists`
builds the two-good economy `Z p = {![1, 1]}`, `Y p = {![2, 2]}` with the
same singletons as bounds, checks every structure field including
Walras' law, and applies the headline. NEGATIVE:
`equilibrium_exists_NEGATIVE` drops the named field `walras` with demand
and supply swapped; every other field still holds, Walras' law fails at
`p = ![1 / 2, 1 / 2]`, and no selections satisfy `x s ≤ y s` in every
good. Composition: the headline imports and applies
`SetValuedGND.setValued_gnd`. Hollow: existence of a clearing price and
selections is derived, not a structure field returned.
