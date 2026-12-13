# Stage 1047: InvariantLaws (stationary distributions)

File: [`formal/InvariantLaws.lean`](../../formal/InvariantLaws.lean) (7 audited declarations; imports Mathlib, `MarkovShocks`, `StationaryLaw`, `StationaryUnique`, `ShareLawConvergence`, `ErgodicShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stationary laws of a finite Markov kernel.

**Results.**

* `stationary_convex`: mixtures of stationary laws are stationary.
* `uniform_doubly`: a doubly stochastic kernel keeps the uniform law.
* `two_state_law`: the stationary law of the Stage 1041 shock.

**Built on.** Stage 613 (`share_law_613`), Stage 614 (`share_law_unique_614`), Stage 615 (`share_law_converge_615`), Stage 638 (`ergodic_share_638`).

Status: **PARTIAL here; existence is closed by Stage 1110** (`MarkovStationary.exists_stationary`). Together the two stages give existence for every finite kernel.

## Not claimed

Existence for every finite kernel (proved in Stage 1110). Uniqueness and rates of convergence.
