# Stage 1450 — MixedOwnershipRegime

# Mixed ownership regime (Stage 1450)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1450: `MixedOwnershipRegime`. This is a separate
draft for that roadmap; it is not integrated into the formal library
and it does not claim the neighbouring draft stages 1417--1446, which
are cited in prose only where named.

Private, cooperative or mutual, and public productive ownership
coexist. A household claim is the sum of its three components, and
the sector shares of surplus sum to one in the matched layer. The
economic content is diversification with limits: a shock that
destroys one sector's component costs a household exactly that
component and no more, so the loss is bounded by the sector's share
of its claim -- but a common shock to all three sectors is not
diversified at all, and a mixed regime whose components are each
below the floor can still clear it only by their sum. Both sides are
proved, so mixture is neither assumed protective nor assumed fragile.

**Results.**

* `claim_decomposition`: the household claim is exactly the sum of private, cooperative and public components.
* `sector_total`: sector shares summing to one distribute exactly the surplus.
* `single_sector_shock_bound`: losing the private component costs exactly that component, and the remaining claim is the other two components.
* `floor_by_sum`: the floor can clear by the sum while every single component is below it, in the stated form.
* `common_shock_not_diversified_NEGATIVE (NEGATIVE)`: a common proportional shock scales the whole claim; at stated numbers the claim falls below the floor although three sectors are present.
* `mixed_ownership_regime (headline)`: decomposition, sector total and shock bound joined.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the three sector components of a household claim, sector shares of surplus, the surplus and the stated floor. No legal form, governance rule or entry condition for any sector is supplied.
**Derived:** the mixed claim and its decomposition, the sector total, the single-sector shock loss, the floor-by-sum form, the common-shock scaling, and the NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251) for landed distribution identities; neighbouring draft stages 1447--1449 and 1451 are prose-cited only, not imported.

**Status: PARTIAL.** The three-component stated-numbers layer is complete as stated. Not yet joined: interaction between sectors through prices and investment, conversion of claims between sectors, governance differences between private, cooperative and public holders, and general-equilibrium closure.

**Not claimed.** No claim that mixture is optimal, stable or politically durable, that sector shocks are independent in any real economy, or any number about a real cooperative, mutual or public body.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`ComparativeFinancialArchitecture.mixed_architecture_construction`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
