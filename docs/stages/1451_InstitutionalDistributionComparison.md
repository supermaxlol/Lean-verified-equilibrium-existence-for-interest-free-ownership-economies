# Stage 1451 — InstitutionalDistributionComparison

# Institutional distribution comparison (Stage 1451)

Roadmap 1417--1466 (Post-Wage Productive Ownership Economy),
Milestone 27 (1447--1451), alternative institutional distribution systems, Stage 1451: `InstitutionalDistributionComparison`. This is a separate
draft for that roadmap; it is integrated into the formal library in v2.33
and it does not claim the neighbouring stages 1417--1446, which
are cited in prose only where named.

The four regimes of Milestone 27 compared at matched surplus `Y`,
household count `n` and floor `f`, so that no regime wins by being
handed more output. At matched numbers the comparison is exact:
universal ownership pays the average `Y / n` to everyone; the
concentrated baseline pays non-owners below that average exactly
when the owner share exceeds the owners' population share in the
stated two-group form; the public regime pays the universal amount
minus deductions per citizen. The ranking therefore reverses with
the deductions and with concentration, and no regime dominates on
both the floor criterion and the maximum-claim criterion at once.
That non-dominance, not a crowned winner, is the comparative result.

**Results.**

* `matched_total`: every regime in the matched layer distributes the same total `Y` in the stated forms.
* `public_below_universal_iff`: the public transfer is below the universal dividend exactly when total deductions are positive, at positive `n`.
* `concentrated_nonowner_below_average_unfolding`: non-owner combined income is below the matched universal total for the same group exactly under the stated share condition.
* `ranking_reversal`: at stated numbers the public regime beats the concentrated non-owner outcome while losing to universal, and with larger deductions loses to both.
* `no_regime_dominates_NEGATIVE (NEGATIVE)`: at stated numbers universal has the higher floor outcome and concentrated has the higher maximum claim, so neither dominates on both criteria.
* `institutional_distribution_comparison (headline)`: matched total and the two exact comparisons joined.
* `witness_concrete`: a concrete non-vacuity witness at stated numbers.

**Supplied:** the matched surplus, household count, floor, owner share and public deductions. Matching production, technology and resources across regimes is a stated assumption of the comparison, not a derived fact; regimes that change production itself are outside this layer.
**Derived:** the matched totals, the exact public-versus-universal and concentrated-versus-average comparisons, the ranking reversal at stated numbers, and the non-dominance NEGATIVE.

**Built on.** `OwnershipDistribution` (Stage 250) and `AutomationOwnership` (Stage 251); neighbouring stages 1447--1450 supply the regime definitions in prose and are not imported, so their formulas are restated here in matched form rather than assumed.

**Status: PARTIAL.** The matched-arithmetic comparison is complete as stated. Not yet joined: regimes changing production, investment or innovation; welfare criteria beyond floor and maximum; political feasibility; transition costs between regimes; general-equilibrium closure.

**Not claimed.** No claim that universal ownership is always optimal, that any regime is best for a real economy, or that matched production is achievable in practice. The comparison disciplines the arithmetic; it does not choose an institution.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`RegimeComparisonFrame.same_economy_shadow_rate`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
