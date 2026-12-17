# Stage 1707 -- CommonCorrespondence

# Common correspondence legs (Stage 1707)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `common_correspondence_PARTIAL` extracts settlement, unit-cost price and simplex legs at one date/tuple from Stage 1321 `same_tuple_legs` (the Stage 1617 tuple legs). A correspondence fixed-point theorem beyond these legs is not proved here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage 1321 `boundaries_negative` unchanged.

**Non-vacuity.** Kernel nonempty witness at unit stocks.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at horizon `1`, date `0`, on the stationary witness tuple. `horizon_drop_NEGATIVE` drops `t < T` at `t = T = 1` with the price path raised after the horizon; the price leg fails there. Hollow leg named: the price leg is the equilibrium structure field `price_eq` projected, not derived in this stage.

**Status: PARTIAL (COMPOSE). Same-tuple legs; full correspondence existence is Stage 1708, price beyond unit-cost pin open.**
