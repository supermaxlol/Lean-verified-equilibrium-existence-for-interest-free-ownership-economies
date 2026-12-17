# Stage 1759 -- EstimatorConsistencyBridge

# Estimator consistency bridge (Stage 1759)

Integrated in v2.34. Scope-extension block 1759--1769 of
`GAP_SWEEP2_1759_PLUS.md` (§1, proposed stage 1759). This file
composes exact named published base theorems in-proof; it redefines
no equilibrium, observable or calibration predicate and imports no
stage integrated in the v2.34 candidate. Duplicate handling: BRIDGE only -- where the base
already proves the leg, this stage names and extracts it, it does
not reprove it. Legs are stated as separate theorems and are never
conjoined into one estimation or equilibrium claim.

**Headline.** The proved content is a non-estimability boundary,
not estimator consistency. No estimator reading only the Stage 1309
observable vector returns the right regime for both witness
economies (`no_observable_only_estimator_NEGATIVE`, extracting
Stage 1360
`EmpiricalIdentificationAndCalibration.regime_not_identified_from_observables`),
and a product moment does not identify its two parameters
separately: rescaling one up and the other down leaves it fixed
(`weak_identification_rescaling`, Stage 1408
`StructuralIdentificationAndCalibration.observational_equivalence_boundary`).
Exact recovery exists only where the base supplies it: at nonzero
scale, `alpha = observedMoment / scale` is equivalent to the moment
equation (`exact_recovery_at_nonzero_scale`, Stage 1408
`single_parameter_identification`) -- exact fibre algebra, not
asymptotic consistency of an estimator from noisy samples.
Widening the calibration tolerance only widens the approximate
fibre (`tolerance_widens_fibre`, Stage 1360 `approx_fibre_mono`),
so tolerance cannot manufacture identification. The Stage 1664
falsifier leg is separate (`falsifier_leg_1664`): accounting
consistency does not imply the joint-equilibrium income prediction.

**Kill criterion applied.** Consistency, standard errors or weak-
identification diagnostics for an estimator of `(s, κ, m, price)`
would need a supplied estimator, a supplied sampling/noise model
and a supplied identification of sample observables with joint-tuple
coordinates. None is in the named base; adding any of them is a new
supplied field, so that claim is PARTIAL and the stage stops at the
boundary above. No sampling distribution is asserted.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Calibration system fields (`alpha`, `beta`, `scale`, `observedMoment`); target vector and tolerance `ε, δ` | Supplied (base hypotheses/fields) |
| Nonzero-scale exact recovery equivalence | Derived in-proof from Stage 1408 `single_parameter_identification` |
| Product-moment rescaling invariance | Derived in-proof from Stage 1408 `observational_equivalence_boundary` |
| Approximate-fibre tolerance monotonicity | Derived in-proof from Stage 1360 `approx_fibre_mono` |
| No observable-only regime estimator; Stage 1664 falsifier | Derived in-proof from Stage 1360 / Stage 1664 named theorems |
| Estimator, sampling model, consistency/asymptotics, standard errors, identification of observables with `(s, κ, m, price)` | Not claimed; PARTIAL residual, stage stops |

**NEGATIVE.** `no_observable_only_estimator_NEGATIVE`: there is no
function from the observable vector to the regime that is correct
on both valid witness economies -- the fibre, not sample size, is
the obstruction on this observable list.

**Non-vacuity.** `witness_concrete`: both regime economies are
valid (Stage 1360 `calibration_witness` leg) and the product moment
`12` is attained at the distinct parameter pairs `(2, 6)` and
`(4, 3)`, so the weak-identification fibre is inhabited.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the exact recovery, weak identification and tolerance legs at the concrete calibration witness system, factor `2` and tolerances `1/10` and `1/5`. `hfactor_drop_NEGATIVE` drops the nonzero-factor hypothesis at factor `0` in the same system; the rescaled product moment equality is false. Hollow legs: the exact recovery and weak identification legs are algebra of the unfolded definitions `momentOf` and `productMomentOf`, so those legs are PARTIAL as identification content.

**Status: PARTIAL (BRIDGE).** The boundary legs are exact; estimator
consistency is not discharged and must not be quoted as closed.
