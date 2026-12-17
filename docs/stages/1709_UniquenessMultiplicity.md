# Stage 1709 -- UniquenessMultiplicity

# Uniqueness and multiplicity characterised (Stage 1709)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `uniqueness_multiplicity_PARTIAL` joins Stage 1028 `uniqueEquilibrium` and `stationaryUnique` (economic uniqueness conditional on supplied primitives) against institutional multiplicity in the NEGATIVE. Uniqueness of the full joint tuple is not claimed (cf. Stages 1651/1652).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Institutional equilibrium not unique (base NEGATIVE unchanged).

**Non-vacuity.** Stage 1028 productive ownership: hypothesis form inhabited conditional on validity.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the concrete `witnessEconomy`. `simplex_drop_NEGATIVE` drops the validity simplex hypothesis on initial shares; the unique-equilibrium leg fails. No hollow leg in the headline; the supplied `s`, `κ`, `m` fields of the economy are named as supplied.

**Status: PARTIAL (COMPOSE). Uniqueness economic/conditional, multiplicity institutional; joint-tuple uniqueness open.**
