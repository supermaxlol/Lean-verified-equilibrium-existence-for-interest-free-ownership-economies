# Stage 260 — Arrow–Debreu existence with production, from primitives

Status: PARTIAL

Lean 4.35 / Mathlib + `GEOverlap`, 9 audited declarations, plus the `witnessEconomy` definition, all
`[propext, Classical.choice, Quot.sound]`. The stage-242 and stage-257 sources are inlined.

Setting: `ArrowDebreu.Economy` — finitely many households and goods; each household has a
continuous quasi-concave utility, a strictly positive endowment and a non-negative profit
share, shares summing to one; one compact convex production set containing inaction;
consumption sets `[0, M]^S`.

- `retr_continuous` — a continuous retraction of price space onto the simplex.
- `profit_continuous` — maximal profit is continuous in prices.
- `budgetW_lhc` — the budget correspondence is lower hemicontinuous when wealth is
  continuous and strictly positive.
- `Economy.dem_closed` — household demand has a closed graph.
- `Economy.N_closed`, `Economy.N_walras` — the net excess-demand correspondence has a
  closed graph and satisfies Walras' law.
- `Economy.equilibrium_exists` — there are a simplex price `p`, a plan `y` maximising
  profit over the production set, and bundles `x i` maximising utility over each budget
  set (endowment value plus profit share), with
  `∑ i, x i s ≤ ∑ i, ω i s + y s` for every good `s`.

Reading: no strict concavity or strict convexity. Demand and supply are correspondences
obtained from the maximum theorem and cleared with the set-valued Gale–Nikaido–Debreu
theorem.

Limits: consumption is bounded by the box `[0, M]^S` and the bound is not removed; one
aggregate production set rather than one per firm; market clearing is with free disposal
(`≤`); finite goods.

Capstone witness/NEGATIVE pair: `formal/Witness260.lean`; see `docs/connect-bridges/CAPSTONE_WITNESSES.md`. PARTIAL; counts unchanged 0 / 2 / 10; no label upgraded.

Four tests (fix brief section 1). Witness:
`ArrowDebreu.Economy.witness_equilibrium_exists` applies the headline to
the concrete economy `witnessEconomy` (distinct linear tastes,
endowments `ω i s = i + s + 1`, equal shares, production set the convex
hull of inaction and `![1, -1]`, `M = 4`), which satisfies every
structure field. NEGATIVE: `ArrowDebreu.Economy.equilibrium_exists_NEGATIVE`
drops the named field `Y_compact` with `Y = Set.univ`, still convex and
containing inaction; profit is then unbounded at any simplex price and
no plan maximises it. The same pair also exists in
`formal/Witness260.lean`. Composition: the stage-242 and stage-257
sources are inlined and the headline applies the set-valued
Gale-Nikaido-Debreu theorem inside the file; no separate stage import is
claimed. Hollow: the price, plan and optimal bundles are derived from
the primitives, not returned from a supplied equilibrium.
