# Stage 1698 -- Markov1118Joint

# Markov Stage 1118 join (Stage 1698)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `markov1118_joint_PARTIAL` joins Stage 1118 `bellman_eq` and `policy_attains`: saving `αβ` attains the Bellman value at every state/capital and its expected utility converges to `V`. Full depreciation and log utility are load-bearing; partial depreciation is Stage 1699, not this file.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Constant supplied share cannot agree with the owner rule at two capital-output ratios (Stage 1117 contrapositive), so the Markov `αβ` rule is not a constant-share rule off stationarity.

**Non-vacuity.** Concrete `α = β = 1/2`, `αβ = 1/4`.

**Status: PARTIAL (COMPOSE). Markov/full-depreciation/log join proved; no partial-depreciation or joint-tuple identification claimed.**

Strict witness: `headline_witness` applies the headline at one state with an explicit fixed-point value. Strict NEGATIVE: `fixed_point_drop_NEGATIVE` drops the fixed-point hypothesis in the same model.
