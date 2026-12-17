/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import NaturalCapitalAndClimateTransition

/-!
# Resource / climate constraints (Stage 1733)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Critical-stock and carbon-budget constraints are exact iff accounting: next natural stock stays at or above critical iff net change covers the margin, and carbon stays within budget iff net emissions fit the headroom (`critical_and_carbon_constraints`, extracting `NaturalCapitalAndClimateTransition.critical_stock_threshold` and `carbon_stock_and_budget`, stated as two legs of one supplied system, not conjoined with the joint tuple). Regeneration, extraction, emissions and sequestration are supplied fields; deriving them from production in the joint tuple is PARTIAL.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Natural/carbon stocks, regeneration, extraction, emissions, sequestration, critical stock, carbon budget | Supplied (base hypotheses/fields) |
| Critical-stock iff, carbon-budget iff, margin/headroom accounting | Derived in-proof from the named base theorem |
| Emissions/extraction derived from joint production; climate damage feedback into productivity | Not claimed; PARTIAL residual |

**NEGATIVE.** `breach_iff_NEGATIVE`: next stock falls below critical iff net change is below minus the margin -- a positive margin today does not protect against a sufficiently negative net change.

**Non-vacuity.** `witness_concrete`: base witness system margin `200` and carbon headroom `100` by direct computation.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the witness system and evaluates both constraint legs. `extraction_drop_NEGATIVE` raises extraction to `400`; next natural stock falls below critical, so that leg fails. Hollow legs named: both iffs are accounting algebra from the stock definitions.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
-/

namespace ResourceClimateConstraints

open NaturalCapitalAndClimateTransition

/-- **Headline (BRIDGE).** Critical-stock and carbon-budget iffs
extracted from the named base theorems. -/
theorem critical_and_carbon_constraints (c : NaturalCapitalSystem) :
    (c.criticalStock ≤ naturalNext c ↔
      c.criticalStock - c.naturalStock ≤ netChange c) ∧
    (carbonNext c ≤ c.carbonBudget ↔
      c.emissions - c.sequestration ≤ carbonHeadroom c) :=
  ⟨(critical_stock_threshold c).2.1,
    (carbon_stock_and_budget c).2.1⟩

/-- **NEGATIVE.** Breach characterisation: falling below critical
is exactly net change below minus the margin. -/
theorem breach_iff_NEGATIVE (c : NaturalCapitalSystem) :
    (naturalNext c < c.criticalStock ↔
      netChange c < -criticalMargin c) :=
  (critical_stock_threshold c).2.2.2.1

/-- **Non-vacuity witness.** Witness margin and headroom. -/
theorem witness_concrete :
    criticalMargin witnessSystem = 200 ∧
      carbonHeadroom witnessSystem = 100 := by
  norm_num [criticalMargin, carbonHeadroom, witnessSystem]

/-- **Strict witness.** The headline at the witness system,
with both constraint legs holding at the witness values. -/
theorem headline_witness :
    (witnessSystem.criticalStock ≤ naturalNext witnessSystem ↔
      witnessSystem.criticalStock - witnessSystem.naturalStock
        ≤ netChange witnessSystem) ∧
    (carbonNext witnessSystem ≤ witnessSystem.carbonBudget ↔
      witnessSystem.emissions - witnessSystem.sequestration
        ≤ carbonHeadroom witnessSystem) ∧
    witnessSystem.criticalStock ≤ naturalNext witnessSystem ∧
    carbonNext witnessSystem ≤ witnessSystem.carbonBudget := by
  have h := critical_and_carbon_constraints witnessSystem
  refine ⟨h.1, h.2, ?_, ?_⟩ <;>
    norm_num [naturalNext, naturalNextOf, carbonNext,
      carbonNextOf, witnessSystem]

/-- **Strict NEGATIVE.** Extraction raised to `400` in the
witness system: net change no longer covers the margin and
next natural stock falls below the critical stock. -/
theorem extraction_drop_NEGATIVE :
    naturalNext { witnessSystem with extraction := 400 }
        < { witnessSystem with extraction := 400
          }.criticalStock ∧
      ¬ ({ witnessSystem with extraction := 400 }.criticalStock
        ≤ naturalNext { witnessSystem with extraction := 400 }) := by
  norm_num [naturalNext, naturalNextOf, witnessSystem]


end ResourceClimateConstraints

#print axioms ResourceClimateConstraints.critical_and_carbon_constraints
#print axioms ResourceClimateConstraints.breach_iff_NEGATIVE
#print axioms ResourceClimateConstraints.witness_concrete
#print axioms ResourceClimateConstraints.headline_witness
#print axioms ResourceClimateConstraints.extraction_drop_NEGATIVE
