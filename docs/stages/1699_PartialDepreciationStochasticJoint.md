# Stage 1699 -- PartialDepreciationStochasticJoint

# Partial-depreciation stochastic joint (Stage 1699)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `partial_depreciation_stochastic_PARTIAL` composes Stage 1193 `clearing_every_history` (factor exhaustion at every history) with `saving_share_state_contingent` (full-depreciation regression of the state-contingent share). The stochastic tuple is not identified with the 1656 tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage 1193 `ownership_does_not_insure_wage_risk` unchanged.

**Non-vacuity.** Concrete `α = β = δ = 1/2`.

**Status: PARTIAL (COMPOSE). Stochastic partial-depreciation legs joined; identification with 1656 and derivation of supplied coordinates remain open.**

Strict witness: `headline_witness` applies the headline at a concrete one-state tuple. Strict NEGATIVE: OPEN. The conclusion does not use the `θ` or price hypotheses, and exhaustion is a coefficient identity, so dropping a named hypothesis does not falsify a leg at the concrete tuple.
