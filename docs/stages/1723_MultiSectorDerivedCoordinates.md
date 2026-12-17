# Stage 1723 -- MultiSectorDerivedCoordinates

# Multi-sector restated in derived coordinates (Stage 1723)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
network, clearing or saving object and imports no neighbouring stage.

**Headline.** `multi_sector_derived_coordinates_PARTIAL` restates
Stage 1660 `multi_sector_joint_equilibrium_bridge` with the
consumption/investment coordinates substituted by derived
expressions: with derived aggregate saving share
`sDer = PartialDepreciationHouseholdSaving.saveShare α
(UnequalPatienceComputeGE.aggPatience βi dist) δ K Y`
(Stage 1177 share at Stage 1181 distribution-weighted patience,
the Stage 1670 derived-`s` object written out from base, since
drafts are not imported), consumption is
`(1 - sDer) * (w * L + r * K)` and investment is
`sDer * (w * L + r * K)`. Aggregate patience lies between the
type bounds (Stage 1181
`aggregate_saving_heterogeneous`), the sector gross output is
the unique non-negative serving vector dominating final demand,
and the scalar clearing identities hold at the substituted
coordinates. The substitution is definitional in the statement;
no second tuple is conjoined.

**Kill criterion applied.** The `JointClearing` hypothesis at
the substituted coordinates, the network final demand, and
admissibility remain supplied: deriving final demand from
household choices at sector prices, sector prices themselves,
derived `m_i` dividend incomes inside the sector tuple, and
identification of gross output with scalar output would each
need new supplied fields. Per the kill criterion the stage
stops at PARTIAL and does not conjoin those unidentified legs.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Network `N`, admissibility, final demand; scalar `A α γ K L C w r p Mh q a` and positivity | Supplied |
| Patience `βi`, distribution `dist` on the simplex, bounds `b ≤ βi i ≤ B`, depreciation `δ` | Supplied |
| `JointClearing` at the substituted consumption/investment coordinates | Supplied hypothesis; kill-criterion residual |
| Aggregate patience between type bounds; `sDer` as explicit function of `dist` | Derived (Stages 1181/1177) |
| Consumption/investment as `(1 - sDer)`/`sDer` shares of factor incomes | Derived by substitution in the statement |
| Unique gross output, sectorwise domination, scalar clearing identities | Derived in-proof (Stages 1347/1174, the Stage 1660 bridge legs) |
| Sector prices, derived final demand, `m_i` in-tuple, gross = scalar output identification | Not claimed; PARTIAL residual |

**NEGATIVE.** Productivity is not feasibility (Stage 1347
`negative_productive_not_feasible`, Stage 1660 NEGATIVE): the admissible gate-failure
network has no feasible gross output, in derived coordinates
exactly as before.

**Non-vacuity.** Two-sector witness network (Stage 1347
`witness_two_sector`) and derived share `1/8` at patience
`(1/2, 3/4)`, equal distribution, `α = δ = 1/2`, `K = Y = 1`
(Stage 1670 witness values, recomputed from base).

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the two-sector witness network, unit stocks, `A = 1`, `α = 1/2`, `γ = 1/4`, wage `1/4`, rent and compute price `1/2` and `1/4`, patience `![1/2, 3/4]` at equal distribution. `distribution_drop_NEGATIVE` drops the distribution simplex at `![1, 1]`; aggregate patience breaks the upper bound leg. Hollow leg named: consumption plus investment equals factor income by `(1 - s) + s` algebra.

**Status: PARTIAL (BRIDGE restatement). Multi-sector bridge in
derived `s` coordinates; clearing tuple and final demand still
supplied, by the kill criterion.**
