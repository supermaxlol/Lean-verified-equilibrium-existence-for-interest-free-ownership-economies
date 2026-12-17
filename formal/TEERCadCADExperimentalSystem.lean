/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import ReproducibleEconomicExperiments

/-!
# TEERCadCADExperimentalSystem (Stage 1611)

TEER roadmap 1517--1616, Stage 1611: `TEERCadCADExperimentalSystem`. Integrated stage. Overlap-audit class:
BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability
kernel, ESC settlement, ownership rights, organs, or Gamma.

**Headline.** `teer_cadcad_experimental_system_margin_projection` is wired directly to the audit-named existing
theorem `ReproducibleEconomicExperiments.trace_length` (imported from `ReproducibleEconomicExperiments`): it applies that theorem to
the same objects and derives the equality read right-to-left. There is no token cited leg
and no unrelated scalar conjunction.

**Witness and NEGATIVE.** `witness_concrete` is a real same-model headline witness: an experiment specification with horizon three and the identity step, whose trace has length four; the NEGATIVE drops the horizon to zero, so the trace has length one.

**Results.** `teer_cadcad_experimental_system_margin_projection`, `witness_concrete`, `zero_horizon_NEGATIVE`.

**Supplied:** the hypotheses of `ReproducibleEconomicExperiments.trace_length` and the concrete objects in
the witness and NEGATIVE. **Derived:** the headline corollary above.

**Built on.** `ReproducibleEconomicExperiments`: `ReproducibleEconomicExperiments.trace_length`, applied in `teer_cadcad_experimental_system_margin_projection`.

**Status: PARTIAL.** The bridge/interface layer above is complete as
stated. Not yet joined: derivation of the stage quantities from the canonical economy, the full roadmap dynamics, and empirical
measurement.

**Not claimed.** No new proof of `ReproducibleEconomicExperiments.trace_length`, no measured-economy claim,
and no claim that the witness objects are measurements.
-/

namespace TEERCadCADExperimentalSystem

/-- Headline bridge/interface corollary: applies `ReproducibleEconomicExperiments.trace_length` to the
same objects and derives the equality read right-to-left. -/
theorem teer_cadcad_experimental_system_margin_projection (step : ReproducibleEconomicExperiments.ExperimentSpec → Nat → ReproducibleEconomicExperiments.EconState → ReproducibleEconomicExperiments.EconState) (spec : ReproducibleEconomicExperiments.ExperimentSpec) :
    spec.horizon + 1 = (ReproducibleEconomicExperiments.runExperiment step spec).length :=
  ((@ReproducibleEconomicExperiments.trace_length step spec)).symm
theorem witness_concrete :
    ({ modelVersion := ⟨1, 0, 0, "witness"⟩, parameters := ⟨0, 0, 0⟩, shock := ⟨0, 0, 0⟩, seedInterface := ⟨0, "seed", 1⟩, horizon := 3, initialState := ⟨0, 0⟩ } : ReproducibleEconomicExperiments.ExperimentSpec).horizon + 1 =
        (ReproducibleEconomicExperiments.runExperiment (fun _ _ s => s)
          ({ modelVersion := ⟨1, 0, 0, "witness"⟩, parameters := ⟨0, 0, 0⟩, shock := ⟨0, 0, 0⟩, seedInterface := ⟨0, "seed", 1⟩, horizon := 3, initialState := ⟨0, 0⟩ } : ReproducibleEconomicExperiments.ExperimentSpec)).length ∧
      (ReproducibleEconomicExperiments.runExperiment (fun _ _ s => s)
        ({ modelVersion := ⟨1, 0, 0, "witness"⟩, parameters := ⟨0, 0, 0⟩, shock := ⟨0, 0, 0⟩, seedInterface := ⟨0, "seed", 1⟩, horizon := 3, initialState := ⟨0, 0⟩ } : ReproducibleEconomicExperiments.ExperimentSpec)).length = 4 := by
  have h := teer_cadcad_experimental_system_margin_projection (fun _ _ s => s) ({ modelVersion := ⟨1, 0, 0, "witness"⟩, parameters := ⟨0, 0, 0⟩, shock := ⟨0, 0, 0⟩, seedInterface := ⟨0, "seed", 1⟩, horizon := 3, initialState := ⟨0, 0⟩ } : ReproducibleEconomicExperiments.ExperimentSpec)
  exact ⟨h, by rw [← h]⟩
/-- NEGATIVE: with horizon dropped to zero, the trace length
is one, not four. -/
theorem zero_horizon_NEGATIVE :
    (ReproducibleEconomicExperiments.runExperiment (fun _ _ s => s)
        ({ modelVersion := ⟨1, 0, 0, "witness"⟩, parameters := ⟨0, 0, 0⟩, shock := ⟨0, 0, 0⟩, seedInterface := ⟨0, "seed", 1⟩, horizon := 0, initialState := ⟨0, 0⟩ } : ReproducibleEconomicExperiments.ExperimentSpec)).length = 1 ∧
      ¬ 3 + 1 = (ReproducibleEconomicExperiments.runExperiment (fun _ _ s => s)
        ({ modelVersion := ⟨1, 0, 0, "witness"⟩, parameters := ⟨0, 0, 0⟩, shock := ⟨0, 0, 0⟩, seedInterface := ⟨0, "seed", 1⟩, horizon := 0, initialState := ⟨0, 0⟩ } : ReproducibleEconomicExperiments.ExperimentSpec)).length := by
  have h := teer_cadcad_experimental_system_margin_projection (fun _ _ s => s) ({ modelVersion := ⟨1, 0, 0, "witness"⟩, parameters := ⟨0, 0, 0⟩, shock := ⟨0, 0, 0⟩, seedInterface := ⟨0, "seed", 1⟩, horizon := 0, initialState := ⟨0, 0⟩ } : ReproducibleEconomicExperiments.ExperimentSpec)
  constructor
  · rw [← h]
  · rw [← h]
    norm_num

end TEERCadCADExperimentalSystem

#print axioms TEERCadCADExperimentalSystem.teer_cadcad_experimental_system_margin_projection
#print axioms TEERCadCADExperimentalSystem.witness_concrete
#print axioms TEERCadCADExperimentalSystem.zero_horizon_NEGATIVE
