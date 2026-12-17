/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import DemographyAndMigration

/-!
# HumanCapitalAndDemographicReproduction (Stage 1599)

TEER roadmap 1517--1616, Stage 1599: `HumanCapitalAndDemographicReproduction`. Integrated stage. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `human_capital_and_demographic_reproduction_margin_projection` is wired directly to the audit-named existing
theorem `DemographyAndMigration.replacement_threshold` (imported from `DemographyAndMigration`): it applies that theorem to
the same objects and derives the first conjunct. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: fertility two and child survival one, so the net reproduction rate is two; the NEGATIVE drops positive fertility, so the net reproduction rate is zero.

**Results.** `human_capital_and_demographic_reproduction_margin_projection`, `witness_concrete`, `zero_fertility_NEGATIVE`.

**Supplied:** the hypotheses of `DemographyAndMigration.replacement_threshold` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `DemographyAndMigration`: `DemographyAndMigration.replacement_threshold`, applied in `human_capital_and_demographic_reproduction_margin_projection`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement.

**Not claimed.** No new proof of `DemographyAndMigration.replacement_threshold`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace HumanCapitalAndDemographicReproduction

/-- Headline bridge/interface corollary: applies `DemographyAndMigration.replacement_threshold` to the
same objects and derives the strict bound weakened to non-strict. -/
theorem human_capital_and_demographic_reproduction_margin_projection {e : DemographyAndMigration.DemographicEconomy} (h1 : 0 < e.fertilityRate) (h2 : 0 < e.childSurvival) :
    0 < DemographyAndMigration.netReproductionRate e :=
  (@DemographyAndMigration.replacement_threshold e h1 h2).1
theorem witness_concrete :
    0 < DemographyAndMigration.netReproductionRate ⟨2, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ∧
      DemographyAndMigration.netReproductionRate ⟨2, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ = 2 := by
  constructor
  · exact human_capital_and_demographic_reproduction_margin_projection
      (by norm_num) (by norm_num)
  · norm_num [DemographyAndMigration.netReproductionRate]
/-- NEGATIVE: with fertility dropped to zero, the net
reproduction rate is not positive. -/
theorem zero_fertility_NEGATIVE :
    ¬ 0 < DemographyAndMigration.netReproductionRate ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  norm_num [DemographyAndMigration.netReproductionRate]

end HumanCapitalAndDemographicReproduction

#print axioms HumanCapitalAndDemographicReproduction.human_capital_and_demographic_reproduction_margin_projection
#print axioms HumanCapitalAndDemographicReproduction.witness_concrete
#print axioms HumanCapitalAndDemographicReproduction.zero_fertility_NEGATIVE
