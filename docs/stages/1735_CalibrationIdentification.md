# Stage 1735 -- CalibrationIdentification

# Calibration identification (Stage 1735)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Calibration gives bounds, not point identification: observables approximately consistent within `ε` lie in `[-ε, 1 + ε]` componentwise (`calibration_bounds_bridge`, composing `EmpiricalIdentificationAndCalibration.calibration_bounds`), while the regime itself is not identified from observables (`regime_not_identified_NEGATIVE`, composing `EmpiricalIdentificationAndCalibration.consistent_not_confirmed`). Any supplied calibration target that selected a regime would be a new supplied field; regime selection by calibration is PARTIAL/stopped.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Valid regime economy, observed vector, tolerance `ε`, approximate consistency | Supplied (base hypotheses/fields) |
| Componentwise calibration bounds | Derived in-proof from the named base theorem |
| Point identification / regime selection from calibrated observables | Not claimed; PARTIAL residual |

**NEGATIVE.** `regime_not_identified_NEGATIVE`: the same observable vector is consistent with both regimes and confirms neither -- consistency is not confirmation.

**Non-vacuity.** `witness_concrete`: both regime economies are valid (`EmpiricalIdentificationAndCalibration.calibration_witness` leg).

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies `calibration_bounds_bridge` at `r0Economy`, observed vector `(1, 1/2, 3/4, 5/8, 1/4)`, tolerance `1/10`. `hclose_drop_NEGATIVE` drops approximate consistency at the same economy and tolerance with observed land share `2`; that hypothesis and the land-share bound leg are both false. No hollow leg identified in the headline conclusion.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
