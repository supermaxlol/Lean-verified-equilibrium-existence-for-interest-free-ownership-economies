# Stage 1049: StochasticBoundaries (stochastic stability boundaries)

File: [`formal/StochasticBoundaries.lean`](../../formal/StochasticBoundaries.lean) (5 audited declarations; imports Mathlib, `MarkovShocks`, `KnifeDichotomy`, `BirkhoffNonErgodic`, `ErgodicShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Where the stochastic stability results stop.

**Results.**

* `ratio_vanishes`: without contributions, the lower-return holding ratio goes to zero.
* `flip_boundary` (NEGATIVE): the flip chain never converges.
* `knife_edge_1049`, `nonergodic_1049`, `ergodic_takeover_1049`: the knife edge, path dependence without ergodicity, and takeover without contributions (Stages 630, 625, 638).

**Built on.** Stages 625, 630, 638 and 1041.

Status: **PROVED for the statements; they mark where stability needs contributions, ergodicity and a non-flipping chain**.

## Not claimed

Stability of the general dynamic stochastic economy. Global stability is not assumed.
