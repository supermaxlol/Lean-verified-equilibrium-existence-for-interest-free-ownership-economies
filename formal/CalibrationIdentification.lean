/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EmpiricalIdentificationAndCalibration

/-!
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
-/

namespace CalibrationIdentification

/-- **Headline (BRIDGE).** Calibration bounds composed in-proof
from `EmpiricalIdentificationAndCalibration.calibration_bounds`. -/
theorem calibration_bounds_bridge {I : Type*} [Fintype I] [Nonempty I]
    {e : IdentificationLimits.RegimeEconomy I}
    (he : IdentificationLimits.RegimeValid e)
    {y : ObservableMap.ObservableVector} {ε : ℝ}
    (hclose : EmpiricalIdentificationAndCalibration.ApproxConsistent
      y ε (IdentificationLimits.regimeObservables e)) :
    y.landCollateralShare ∈ Set.Icc (-ε) (1 + ε) ∧
    y.investmentRate ∈ Set.Icc (-ε) (1 + ε) ∧
    y.topShare ∈ Set.Icc (-ε) (1 + ε) ∧
    y.herf ∈ Set.Icc (-ε) (1 + ε) ∧
    y.defaultRate ∈ Set.Icc (-ε) (1 + ε) :=
  EmpiricalIdentificationAndCalibration.calibration_bounds he hclose

/-- **NEGATIVE.** Consistent with both regimes, confirms neither:
calibration does not identify the regime. -/
theorem regime_not_identified_NEGATIVE :
    ¬ EmpiricalIdentificationAndCalibration.ConfirmsRegime
        (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        IdentificationLimits.Regime.R0 ∧
      ¬ EmpiricalIdentificationAndCalibration.ConfirmsRegime
        (I := Fin 2) ⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩
        IdentificationLimits.Regime.R1 :=
  ⟨EmpiricalIdentificationAndCalibration.consistent_not_confirmed
      |>.2.2.1,
    EmpiricalIdentificationAndCalibration.consistent_not_confirmed
      |>.2.2.2⟩

/-- **Non-vacuity witness.** Both regimes valid. -/
theorem witness_concrete :
    IdentificationLimits.RegimeValid
        IdentificationLimits.r0Economy ∧
      IdentificationLimits.RegimeValid
        IdentificationLimits.r1Economy :=
  ⟨EmpiricalIdentificationAndCalibration.calibration_witness.1,
    EmpiricalIdentificationAndCalibration.calibration_witness.2.1⟩


/-- **Strict headline witness.** Headline applied at the valid
`r0Economy`, observed vector `(1, 1/2, 3/4, 5/8, 1/4)` and
tolerance `1/10`, with approximate consistency discharged from
the base calibration witness fibre membership. -/
theorem headline_witness :
    (⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ :
        ObservableMap.ObservableVector).landCollateralShare
        ∈ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) ∧
    (⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ :
        ObservableMap.ObservableVector).investmentRate
        ∈ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) ∧
    (⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ :
        ObservableMap.ObservableVector).topShare
        ∈ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) ∧
    (⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ :
        ObservableMap.ObservableVector).herf
        ∈ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) ∧
    (⟨1, 1 / 2, 3 / 4, 5 / 8, 1 / 4⟩ :
        ObservableMap.ObservableVector).defaultRate
        ∈ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) :=
  calibration_bounds_bridge witness_concrete.1
    (EmpiricalIdentificationAndCalibration.calibration_witness
      |>.2.2.2.2.1)

/-- **Strict NEGATIVE (drop `hclose`).** Same valid economy and
tolerance `1/10`, but observed land share `2`: approximate
consistency is false and the headline bound leg for that
coordinate is false. -/
theorem hclose_drop_NEGATIVE :
    ¬ EmpiricalIdentificationAndCalibration.ApproxConsistent
        (⟨2, 0, 0, 0, 0⟩ : ObservableMap.ObservableVector) (1 / 10)
        (IdentificationLimits.regimeObservables
          IdentificationLimits.r0Economy) ∧
    (⟨2, 0, 0, 0, 0⟩ :
        ObservableMap.ObservableVector).landCollateralShare
        ∉ Set.Icc (-(1 / 10 : ℝ)) (1 + 1 / 10) := by
  obtain ⟨ho0, -⟩ := IdentificationLimits.observables_pair
  constructor
  · intro h
    have hc := h.landCollateralShare_close
    rw [ho0] at hc
    norm_num at hc
  · norm_num

end CalibrationIdentification

#print axioms CalibrationIdentification.calibration_bounds_bridge
#print axioms CalibrationIdentification.regime_not_identified_NEGATIVE
#print axioms CalibrationIdentification.witness_concrete
#print axioms CalibrationIdentification.headline_witness
#print axioms CalibrationIdentification.hclose_drop_NEGATIVE
