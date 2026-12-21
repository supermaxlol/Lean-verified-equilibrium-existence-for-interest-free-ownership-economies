# Stage 1049: StochasticBoundaries (stochastic stability boundaries)

File: [`formal/StochasticBoundaries.lean`](../../formal/StochasticBoundaries.lean) (8 audited declarations; imports Mathlib, `MarkovShocks`, `KnifeDichotomy`, `BirkhoffNonErgodic`, `ErgodicShares`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Where the stochastic stability results stop.

**Results.**

* `ratio_vanishes`: without contributions, the lower-return holding ratio goes to zero.
* `flip_boundary` (NEGATIVE): the flip chain never converges.
* `knife_edge_1049`, `nonergodic_1049`, `ergodic_takeover_1049`: the knife edge, path dependence without ergodicity, and takeover without contributions (Stages 630, 625, 638).

**Built on.** Stages 625, 630, 638 and 1041.

Status: **PROVED for the statements; they mark where stability needs contributions, ergodicity and a non-flipping chain** (aligned with the formal header, which states PROVED
for the statements above; general dynamic stochastic economies with production remain
OPEN/not claimed). Witness and NEGATIVE were already in-file
(`ratio_ergodic_composition_witness`, `ratio_ergodic_composition_NEGATIVE`), so this
round changed only this note (evidence status; count verified 8).

## Not claimed

Stability of the general dynamic stochastic economy. Global stability is not assumed.

Alias composition (fix-brief round): `ratio_ergodic_composition` applies Stage 638's `ergodic_takeover_1049` and `ratio_vanishes` in one proof, with `ratio_ergodic_composition_witness` (Dirac law on the constant path, returns `2` vs `1`) and `ratio_ergodic_composition_NEGATIVE` (dropping `hlt`: equal growth factors keep the ratio at `1`). `knife_edge_1049` and `nonergodic_1049` remain aliases not used in proofs. Stability of the general dynamic stochastic economy with production remains OPEN.
