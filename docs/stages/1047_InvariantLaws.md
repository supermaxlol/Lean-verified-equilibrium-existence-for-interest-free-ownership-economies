# Stage 1047: InvariantLaws (stationary distributions)

File: [`formal/InvariantLaws.lean`](../../formal/InvariantLaws.lean) (10 audited declarations; imports Mathlib, `MarkovShocks`, `StationaryLaw`, `StationaryUnique`, `ShareLawConvergence`, `ErgodicShares`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Stationary laws of a finite Markov kernel.

**Results.**

* `stationary_convex`: mixtures of stationary laws are stationary.
* `uniform_doubly`: a doubly stochastic kernel keeps the uniform law.
* `two_state_law`: the stationary law of the Stage 1041 shock.

**Built on.** Stage 613 (`share_law_613`), Stage 614 (`share_law_unique_614`), Stage 615 (`share_law_converge_615`), Stage 638 (`ergodic_share_638`).

Status: the formal header states no PROVED/PARTIAL label (existence for every finite
kernel, uniqueness and convergence rates not claimed here; the in-file composition is
labelled PARTIAL integration, with uniqueness and rates OPEN). Label mismatch flagged:
this note previously said **PARTIAL here; existence is closed by Stage 1110**, which has
no counterpart label in the formal header; no label is upgraded or asserted beyond the
header. Witness and NEGATIVE were already in-file
(`two_state_share_composition_witness`, `two_state_share_composition_NEGATIVE`), so this
round changed only this note (label alignment; count verified 10).

## Not claimed

Existence for every finite kernel (proved in Stage 1110). Uniqueness and rates of convergence.

Alias composition (fix-brief round): `two_state_share_composition` applies Stage 613's `share_law_613` and `two_state_law` in one proof, with `two_state_share_composition_witness` (unit returns/contributions, Dirac law, flip kernel) and `two_state_share_composition_NEGATIVE` (dropping `hcol` in `uniform_doubly`: both states sent to state `0` does not keep the uniform law). `share_law_unique_614`, `share_law_converge_615` and `ergodic_share_638` remain aliases not used in proofs. Uniqueness and convergence rates remain OPEN here.
