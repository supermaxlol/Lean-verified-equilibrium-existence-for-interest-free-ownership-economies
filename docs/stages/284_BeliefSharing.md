# Stage 284 — Heterogeneous beliefs under log utility

Status: **PARTIAL** (relabelled from PROVED: the headline leans on a supplied input listed in this line). Log utility only. Beliefs, market belief and output are positive. Cost equals wealth only when beliefs sum to one. Clearing needs the market belief to be the wealth weighted belief. Those normalisations are not hypotheses of every headline.

Lean 4.35 + Mathlib. 6 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

Setting: finite states, output `Y s > 0`. Each household has log felicity and its own probabilities `π`; the market belief `P` is the wealth-weighted average of beliefs. Prices `P s / Y s`.

- `belief_optimal`: the bundle `w * π s / P s * Y s` (wealth share, scaled state by state by own belief over market belief) is optimal for a household with wealth share `w`.
- `belief_cost`: this bundle costs exactly the household's wealth.
- `belief_clears`: the bundles use exactly output in every state.
- `belief_common`: where a household's belief equals the market belief, it holds exactly its wealth share.

Reading: with disagreement, each household holds a share of output that tilts towards the states it finds more likely than the market does. Constant-share ownership returns exactly when beliefs agree.

Limits: log utility only; beliefs are exogenous; no learning or dynamics.

Four tests: `witness_belief_optimal` constructs own and market beliefs
1/2, 1/2, output 2, 4, wealth share 1/2 and the belief bundle ![1, 2] as
rival, satisfying every hypothesis, then applies the headline.
`belief_optimal_NEGATIVE` drops the named budget hypothesis in the same
model: the whole-output bundle ![2, 4] gives strictly higher expected log
utility under own beliefs, so optimality fails. The PARTIAL label and its
normalisation limits above are unchanged. Composition with earlier stages
remains OPEN: this module is Mathlib-only. No statement changed.
