# Stage 1702 -- InstitutionalSelectionDerived

# Institutional selection derived (Stage 1702)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `institutional_selection_derived_PARTIAL` composes `MarkovPerfectGovernanceExistence.admissible_equilibrium_exists`, `equilibrium_value_bound` and `adoption_dichotomy` (Stage 1657 stationary leg): admissible institutional data select a stationary voting equilibrium with invariant law. Admissibility itself is supplied, so selection is derived relative to it, not from primitives.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage base `negative_equilibrium_not_unique` unchanged: institutional selection need not be unique.

**Non-vacuity.** Concrete distribution witness `![1,0]`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the concrete cycle data with its admissibility proof. `discount_drop_NEGATIVE` replaces discount `1/2` by `2`, dropping `discount < 1`; the value-bound leg is then unsatisfiable. The payoff bound in that leg is the supplied admissibility field, named here as supplied, not derived.

**Status: PARTIAL (COMPOSE). Selection derived from supplied admissibility; derivation of admissibility/institutional coordinates from the economic tuple remains open.**
