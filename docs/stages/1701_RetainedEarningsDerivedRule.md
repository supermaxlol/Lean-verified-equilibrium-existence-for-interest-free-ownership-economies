# Stage 1701 -- RetainedEarningsDerivedRule

# Retained-earnings derived rule (Stage 1701)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `retained_earnings_derived_rule_PARTIAL` composes Stage 1645 base `OptimalComputeRetentionPayout.optimal_retention_exists` with `FundingPortfolioAndGoodsClosure.retained_distribution_split`: the least-retention target-meeting policy pays the distribution in an exact surplus split. Target, inflow and surplus remain supplied; the retained coordinate is derived only as this split, not yet inside the 1656 tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** No split above surplus, as stated.

**Non-vacuity.** Concrete retention optimum at stated numbers.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at `κ = 1/2`, `I = 3/2`, `T = 2`, surplus `3`, top-up `1`, minimum retained `1`. `bound_drop_NEGATIVE` drops the surplus bound at surplus `2` in the same model. No hollow leg: every conclusion leg is produced by the two base theorems.

**Status: PARTIAL (COMPOSE). Retained rule derived as split; insertion into the common 1656 tuple not proved.**
