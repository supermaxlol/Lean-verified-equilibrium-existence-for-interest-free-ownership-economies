# Stage 286 — Dynamic ownership equilibrium: a Lucas tree with log utility

Status: PARTIAL

Lean 4.35 + Mathlib. 8 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: finitely many Markov states `S`, transition weights `π s s'` summing to one, output `Y s > 0`, discount `0 < β < 1`, log felicity. One asset, the claim to all future output, priced at `p s = β / (1 - β) * Y s`. Value function `V θ s = log θ / (1 - β) + v s`, where `v` solves `v s = log (Y s) + β * ∑ π s s' * v s'`.

- `tree_price_euler`: the price satisfies the Euler equation `p s / Y s = β * ∑ π s s' * (p s' + Y s') / Y s'`.
- `hold_bellman`: for any consumption and next-period share affordable from share `θ`, `log c + β/(1-β) * log θ' ≤ log θ / (1-β) + log (Y s)`.
- `hold_bellman_eq`: equality when the household consumes its share of output and keeps its share.
- `tree_bellman`: `V` satisfies the Bellman inequality against every affordable choice.
- `tree_bellman_eq`: holding the share forever attains it.
- `tree_clears`: constant shares summing to one consume exactly output.

Reading: in an infinite-horizon economy with Markov output, every household holding a constant share of the tree forever, and consuming that share of output each period, is an equilibrium, with the tree price in closed form. Ownership needs no debt in the dynamic setting either.

Limits: log utility only (no general CRRA); the value function `v` is assumed to solve its linear equation (existence follows from stage 258's contraction but is not re-derived here); optimality is shown through the Bellman inequality, and the step from the Bellman inequality to optimality against whole plans with a transversality condition is not re-proved in this file (see stages 264, 277 for the saver side); uniqueness of equilibrium is not claimed.


Update (Stage 1112): the tree is now priced for every CRRA level, with one price-dividend ratio and the Euler equation for every holder. Optimality of holding against all plans for `γ ≠ 1` stays OPEN.

Update (Stage 1114): holding the share is now proved optimal for every CRRA level, not only log, through the Bellman equation and a verification argument over all history-dependent plans.

Four tests: `tree_bellman_witness` constructs two states, transition weights 1/2 to each, output ![2, 4], discount 1/2, value correction ![5/2 log 2, 7/2 log 2], share 1/2 kept, consumption 1, satisfying every hypothesis with the budget met with equality, then applies `tree_bellman`. `tree_bellman_NEGATIVE` drops the named budget hypothesis `hbud` in the same model: consumption 4 is unaffordable and the Bellman conclusion fails. Composition: the module is Mathlib-only and does not import an earlier stage, so composition with earlier stages remains OPEN; inside the module the NEGATIVE uses `tree_bellman_eq`. Hollow: the conclusion is not a supplied hypothesis or field, but `v` solving its equation is supplied, so PARTIAL stands. No statement changed.
