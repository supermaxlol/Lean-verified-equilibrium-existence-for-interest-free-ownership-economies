# Stage 1677 -- PatienceScaleInvariance

# Patience scale invariance (Stage 1677)

Roadmap closure 1667--1696, Milestone 47, Stage 1677:
`PatienceScaleInvariance`. Integrated in v2.34. Classified BRIDGE by the overlap
audit: the rescaling leg is already inside Stage 1318
`HouseholdOptimalityBinding.kappa_not_identified_on_path` and Stage
1249 `EndogenousIncomeExpenditureSaving.saving_weights_not_identified`;
the new content is the standalone scale/ratio characterisation of
the Stage 909 saving step, stated without an equilibrium tuple so
Stages 1678--1679 can cite the exact fibre.

**Results.** `saveStep_scale_invariant`: rescaling every patience
weight by one nonzero constant leaves `ConstrainedShares.saveStep`
unchanged, at arbitrary shares. `saveStep_ratio`: when the
normalising sum and the denominator share are nonzero, the ratio of
two successor shares equals the ratio of the two patience-weighted
current shares, so ratios -- not levels -- are what the successor
carries.

**Built on.** Stage 909 `ConstrainedShares.saveStep` (definition
unfolded in proof); Stage 1318 `kappa_not_identified_on_path` is the
on-path form this bridges, not re-proved here.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Weights `w`, shares `x`, scale `c ≠ 0` | Supplied |
| Successor shares under `c • w` equal those under `w` | Derived |
| Successor-share ratios equal weighted-share ratios | Derived, under the named nonzero hypotheses |
| Level of patience from successor shares | Not identified; NEGATIVE |
| That `w` equals any equilibrium `par.κ` or `par.βi` | Not claimed; Stages 1318/1679 |

**NEGATIVE.** `level_not_identified_NEGATIVE`: distinct positive
weight profiles `(1, 2)` and `(2, 4)` give the identical saving step
at shares `(1/2, 1/2)`. Successor shares alone cannot pin the level
of patience; this is the fibre Stage 1678 normalises and Stage 1679
closes only with an extra condition.

**Non-vacuity.** `witness_concrete`: at weights `(1, 2)` and equal
shares the successor is `(1/3, 2/3)`, computed from the definition.

**Status: PROVED (BRIDGE).** Scale invariance and the ratio
characterisation are proved as stated. This closes no part of the
Stage 1656 PARTIAL by itself: it names the exact non-identification
fibre that a normalisation or an identification condition must cut.

**Not claimed.** Identification of patience levels, of `par.κ`, or
of saving fractions in any equilibrium tuple.

Strict witness: `headline_witness` applies scale invariance at weights `(1, 2)`, equal shares, scale `2`. Strict NEGATIVE: `scale_zero_drop_NEGATIVE` drops the nonzero-scale hypothesis.
