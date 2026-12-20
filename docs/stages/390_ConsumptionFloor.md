# Stage 390: sequential incomplete-markets equilibrium on an event tree (CRRA, γ > 1)

Status: PARTIAL

Lean 4.35 + Mathlib. 42 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/ConsumptionFloor.lean`](../../formal/ConsumptionFloor.lean).

## What is proved

`equilibrium_exists`: on a finite event tree with one good at every node, assets traded at nodes
with non-negative payoffs at the children, heterogeneous CRRA households with `γ > 1`, positive
endowments and weights, and a quantitative non-redundancy condition on traded payoffs (`hinvM`),
there are asset prices (every traded price strictly positive) and portfolios such that each
household's plan is optimal among all portfolios with positive consumption, every asset market
clears at every node, and goods clear. `example_two_period` shows the hypotheses are jointly satisfiable.

## How

* `floor`: a price-free floor under consumption for any plan at least as good as the endowment
  (it uses `γ > 1`), hence a price-free bound on asset prices (`price_bound`).
* `theta_bound`: holdings bounded without a portfolio limit; `exists_demand`: truncated demand
  constructed (existence, uniqueness, continuity), not assumed.
* Brouwer on a price box (`box_fixed`), clearing at the cap and at the floor (`clear_at_cap`,
  `clear_at_box`), then the box is removed (`exists_equilibrium`).

## Limits (stated honestly)

* `γ > 1` only. For `γ ≤ 1` utility levels give no floor; this route does not apply.
* Non-negative payoffs; quantitative non-redundancy; finite depth; one good per node.
* Classical in spirit; new as a machine-checked proof for this stated class.

Four tests (fix brief section 1). Witness: `witness_equilibrium_exists`
checks every hypothesis on the concrete economy of
`example_two_period` (root with two children, one asset traded only at
the root paying `![0, 1, 2]`, two households with `γ = ![2, 2]`, unit
weights and endowments) and applies `equilibrium_exists` in its full
form. NEGATIVE: `equilibrium_exists_NEGATIVE` drops the named
hypothesis `he : ∀ i n, 0 < e i n` with zero endowments; every other
hypothesis holds, but positive consumption for both households at the
root cannot clear against zero aggregate endowment, so no equilibrium
exists. Composition: OPEN across stages — apart from the Brouwer
fixed-point import the file does not import the earlier sequential-
market stages; inside the file the witness reuses `exPar`, `exRank`,
`exD`, `exTr` and their hypothesis proofs. Hollow: prices, portfolios,
mask, positivity, optimality and clearing are derived by the
headline.
