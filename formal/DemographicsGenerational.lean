/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import DemographyAndMigration

/-!
# Demographics / generational (Stage 1732)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Generational replacement is a threshold theorem, not a supplied growth rate: next-generation adults equal `netReproductionRate e * adults`, shrinking below, fixed at, and growing above replacement `1` (`replacement_threshold_bridge`, extracting `DemographyAndMigration.replacement_threshold`). Fertility and survival are supplied fields; deriving them from household optimisation in the joint tuple would be a new supplied field, so endogenous fertility is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Fertility rate, child survival and other demographic fields | Supplied (base hypotheses/fields) |
| Net reproduction rate sign, generational map and the three threshold regimes | Derived in-proof from the named base theorem |
| Endogenous fertility/survival derived from joint tuple; age-structure identification with ownership cohorts | Not claimed; PARTIAL residual |

**NEGATIVE.** `below_replacement_shrinks_NEGATIVE`: if `netReproductionRate e < 1` every positive adult generation strictly shrinks -- no stationary positive generation exists below replacement.

**Non-vacuity.** `witness_concrete`: the threshold equivalence `netReproductionRate e < 1 ↔ fertilityRate < 1 / childSurvival` at positive fertility/survival, extracted from the base theorem.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at fertility `2`, child survival `1/2`, net reproduction rate `1`. `fertility_drop_NEGATIVE` sets fertility `-1`, dropping positivity; the positive net reproduction leg fails. Hollow leg named: the generational map is the net reproduction rate times adults by definition.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
-/

namespace DemographicsGenerational

open DemographyAndMigration

/-- **Headline (BRIDGE).** Replacement threshold extracted from
`DemographyAndMigration.replacement_threshold`. -/
theorem replacement_threshold_bridge {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival) :
    0 < netReproductionRate e ∧
    (∀ adults : ℝ, 0 < adults →
      (netReproductionRate e < 1 → generationAdults e adults < adults) ∧
      (netReproductionRate e = 1 → generationAdults e adults = adults) ∧
      (1 < netReproductionRate e → adults < generationAdults e adults)) :=
  ⟨(replacement_threshold hf hsc).1,
    (replacement_threshold hf hsc).2.2.1⟩

/-- **NEGATIVE.** Below replacement, positive generations shrink
strictly; stationarity at a positive level is impossible. -/
theorem below_replacement_shrinks_NEGATIVE {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival)
    (hbelow : netReproductionRate e < 1) {adults : ℝ}
    (ha : 0 < adults) :
    generationAdults e adults < adults ∧
      generationAdults e adults ≠ adults :=
  ⟨((replacement_threshold hf hsc).2.2.1 adults ha).1 hbelow,
    ne_of_lt (((replacement_threshold hf hsc).2.2.1 adults ha).1 hbelow)⟩

/-- **Non-vacuity witness.** Threshold in fertility units. -/
theorem witness_concrete {e : DemographicEconomy}
    (hf : 0 < e.fertilityRate) (hsc : 0 < e.childSurvival) :
    (netReproductionRate e < 1 ↔
      e.fertilityRate < 1 / e.childSurvival) ∧
    0 < netReproductionRate e :=
  ⟨(replacement_threshold hf hsc).2.2.2.1,
    (replacement_threshold hf hsc).1⟩

/-- Concrete demographic economy for the strict witness:
fertility `2`, child survival `1/2`, net reproduction rate `1`. -/
noncomputable def witnessDemography : DemographicEconomy where
  fertilityRate := 2
  childSurvival := 1 / 2
  adultSurvival := 1
  oldSurvival := 0
  householdFormationRate := 0
  householdDissolutionRate := 0
  netMigrationRate := 0
  migrationCost := 0
  childRearingCost := 0
  fixedHouseholdCost := 0

/-- **Strict witness.** The headline at `witnessDemography`,
with replacement exactly at rate `1`. -/
theorem headline_witness :
    0 < netReproductionRate witnessDemography ∧
    (∀ adults : ℝ, 0 < adults →
      (netReproductionRate witnessDemography < 1 →
        generationAdults witnessDemography adults < adults) ∧
      (netReproductionRate witnessDemography = 1 →
        generationAdults witnessDemography adults = adults) ∧
      (1 < netReproductionRate witnessDemography →
        adults < generationAdults witnessDemography adults)) ∧
    generationAdults witnessDemography 100 = 100 := by
  have h := replacement_threshold_bridge
    (e := witnessDemography) (by norm_num [witnessDemography])
    (by norm_num [witnessDemography])
  refine ⟨h.1, h.2, ?_⟩
  norm_num [generationAdults, netReproductionRate,
    witnessDemography]

/-- **Strict NEGATIVE.** Fertility positivity dropped at
fertility `-1` in the same economy: net reproduction rate is
negative, so the positivity leg fails. -/
theorem fertility_drop_NEGATIVE :
    ¬ (0 : ℝ)
        < { witnessDemography with fertilityRate := -1
          }.fertilityRate ∧
      ¬ 0 < netReproductionRate
          { witnessDemography with fertilityRate := -1 } := by
  norm_num [netReproductionRate, witnessDemography]


end DemographicsGenerational

#print axioms DemographicsGenerational.replacement_threshold_bridge
#print axioms DemographicsGenerational.below_replacement_shrinks_NEGATIVE
#print axioms DemographicsGenerational.witness_concrete
#print axioms DemographicsGenerational.witnessDemography
#print axioms DemographicsGenerational.headline_witness
#print axioms DemographicsGenerational.fertility_drop_NEGATIVE
