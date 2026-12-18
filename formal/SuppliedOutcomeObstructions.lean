/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import ClosureCapstone
import ClosedConditionalCapstone
import OnePathCapstone
import JointMarketOwnershipBalance1810

/-!
# Connect obstructions: supplied outcomes in capstone joins
# (NEGATIVE exhibits, PARTIAL labels unchanged)

Three exact obstructions to joining earlier capstones on one
dated path, each at concrete numbers, each composing the
named existing theorem. No conjunction of separate legs is
presented as an equilibrium anywhere in this file.

1. Stage 1716 stochastic leg. `StochGE` carries the dated
paths `K Kc L C` as supplied structure fields, and Stage 1193
`clearing_every_history` assumes only their positivity.
`stochastic_paths_not_pinned_NEGATIVE` exhibits two stochastic
economies differing only in the supplied capital path
(`K = 1` against `K = 2` at every history and date), both
satisfying factor exhaustion at every history. The Stage 1716
headline therefore does not derive, pin or identify the
stochastic path, and cannot be joined to the deterministic
tuple by quoting exhaustion: a successor law for `K Kc L C`
identified with the deterministic successor is the missing
theorem, not a relabelling.

2. Stage 1781 checklist. `ClosedConditionalLabel` is a
conjunction of supplied evidence propositions.
`label_not_earned_on_round2_evidence_NEGATIVE` instantiates
the evidence at exactly the round-2 status (evidence holds
only for `closedConditional` residuals, of which there are
none) and proves the label fails, with residual 1 named as
survivor, composing Stage 1781 `partial_of_missing_residual`
and `round2_counts`. Conversely the label holds at
`fun _ => True` evidence (Stage 1781 `witness_concrete`), so
the checklist definition alone earns nothing in either
direction: only audited in-tuple evidence per residual can.

3. Stage 1790 against Stage 1803/1810 price semantics. In the
Stage 1790 dated economy `ph` is the dividend pool, a level:
at its witness `ph = 1`. In Stage 1803 `claimPrice` is the
accounting ratio `S / (S + R)`: at its witness `1 / 2`. The
successor capitals also differ (`3 / 4` against `5 / 4` at
unit initial capital in both witnesses, because the saving
shares and production functions differ).
`price_semantics_NEGATIVE` records the four values and the
two inequalities: any identification of the Stage 1790 path
with the Stage 1810 path preserving initial capital, the
price coordinate and successor capital is false at the
witnesses. Joining them requires the semantic restatement
already named in Stages 1802/1807 (pool against price,
legacy `s_eq`), not a bridge theorem between the witnesses.

Four tests. Witness: each exhibit is at the named stage
witness with exact values. NEGATIVE: the three theorems
themselves, each dropping the identification hypothesis a
join would need. Composition: Stage 1193
`clearing_every_history`, Stage 1716 `witnessStochGE`, Stage
1781 `partial_of_missing_residual` / `round2_counts`, Stage
1803 `witness_concrete`, Stage 1790 witness primitives.
Hollow: no leg is a supplied hypothesis restated; each
conclusion is an inequality or a failed label derived from
the composed theorems. Counts unchanged: 0
closed-conditional, 2 NEGATIVE-bounded, 10 PARTIAL.
-/

namespace SuppliedOutcomeObstructions

/-- Factor exhaustion at every history, the Stage 1716
stochastic leg, for a given stochastic economy. -/
def Exhaustion (E :
    StochasticWorkerOwnerGEPartialDepreciation.StochGE
      (Fin 1) (Fin 1)) : Prop :=
  ∀ h t,
    ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
        (E.K h t) (E.L h t) (E.C h t) * E.K h t
      + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.L h t
      + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
          (E.K h t) (E.L h t) (E.C h t) * E.C h t
      = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t

theorem exhaustion_of_pos (E :
    StochasticWorkerOwnerGEPartialDepreciation.StochGE
      (Fin 1) (Fin 1))
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) : Exhaustion E :=
  fun h t =>
    (StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
      E (θ := 1 / 2) (p := 1) (by norm_num) (by norm_num)
      (by norm_num) hK hL hC).1 h t |>.2.2.2

/-- **NEGATIVE 1: stochastic paths are supplied, not pinned.**
Two economies differing only in the supplied capital path,
both exhausting output at every history. -/
theorem stochastic_paths_not_pinned_NEGATIVE :
    Exhaustion ClosureCapstone.witnessStochGE
    ∧ Exhaustion { ClosureCapstone.witnessStochGE with
        K := fun _ _ => 2 }
    ∧ ClosureCapstone.witnessStochGE.K (fun _ => 0) 0 = 1
    ∧ ({ ClosureCapstone.witnessStochGE with
        K := fun _ _ => (2 : ℝ) }).K (fun _ => 0) 0 = 2
    ∧ ClosureCapstone.witnessStochGE.K (fun _ => 0) 0
        ≠ ({ ClosureCapstone.witnessStochGE with
            K := fun _ _ => (2 : ℝ) }).K (fun _ => 0) 0 := by
  refine ⟨exhaustion_of_pos _ (fun _ _ => by
        norm_num [ClosureCapstone.witnessStochGE])
      (fun _ _ => by norm_num [ClosureCapstone.witnessStochGE])
      (fun _ _ => by norm_num [ClosureCapstone.witnessStochGE]),
    exhaustion_of_pos _ (fun _ _ => by norm_num)
      (fun _ _ => by norm_num [ClosureCapstone.witnessStochGE])
      (fun _ _ => by norm_num [ClosureCapstone.witnessStochGE]),
    rfl, rfl, by norm_num [ClosureCapstone.witnessStochGE]⟩

/-- **NEGATIVE 2: label not earned on round-2 evidence.**
Evidence instantiated at the round-2 status fails the
checklist, residual 1 named survivor. -/
theorem label_not_earned_on_round2_evidence_NEGATIVE :
    ¬ ClosedConditionalCapstone.ClosedConditionalLabel
        (fun r => ClosedConditionalCapstone.round2Status r
          = ClosedConditionalCapstone.Round2Status.closedConditional)
        True True
    ∧ ClosedConditionalCapstone.Residual.datedPathIdentification
        ∈ ClosedConditionalCapstone.Survivors
          (fun r => ClosedConditionalCapstone.round2Status r
            = ClosedConditionalCapstone.Round2Status.closedConditional)
    ∧ (ClosedConditionalCapstone.allResiduals.filter
          (fun r => ClosedConditionalCapstone.round2Status r
            = ClosedConditionalCapstone.Round2Status.closedConditional)).length
        = 0 := by
  have hmiss : ¬ (ClosedConditionalCapstone.round2Status
        ClosedConditionalCapstone.Residual.datedPathIdentification
      = ClosedConditionalCapstone.Round2Status.closedConditional) := by
    decide
  obtain ⟨hlabel, hsurv⟩ :=
    ClosedConditionalCapstone.partial_of_missing_residual
      (residualEvidence := fun r =>
        ClosedConditionalCapstone.round2Status r
          = ClosedConditionalCapstone.Round2Status.closedConditional)
      (scopeGate := True) (processGate := True)
      (r := ClosedConditionalCapstone.Residual.datedPathIdentification)
      hmiss
  exact ⟨hlabel, hsurv,
    ClosedConditionalCapstone.round2_counts.1⟩

/-- **NEGATIVE 3: price semantics differ at the witnesses.**
Stage 1790 `ph` is the dividend pool `1`; Stage 1803 claim
price is the ratio `1 / 2`; successor capitals `3 / 4`
against `5 / 4` from unit initial capital. -/
theorem price_semantics_NEGATIVE :
    DatedJointExistence.dividendPool
        DatedJointExistence.witnessPar 1 = 1
    ∧ ConstructiveDatedEconomy1803.claimPrice
        ConstructiveDatedEconomy1803.witnessPar 0
        ConstructiveDatedEconomy1803.witnessState = 1 / 2
    ∧ DatedJointExistence.dividendPool
          DatedJointExistence.witnessPar 1
        ≠ ConstructiveDatedEconomy1803.claimPrice
            ConstructiveDatedEconomy1803.witnessPar 0
            ConstructiveDatedEconomy1803.witnessState
    ∧ (1 - DatedJointExistence.witnessPar.δ) * 1
        + DatedJointExistence.sOf DatedJointExistence.witnessPar
            1 (fun _ => 1)
          * (DatedJointExistence.witnessPar.A * 1) = 3 / 4
    ∧ (ConstructiveDatedEconomy1803.successor
        ConstructiveDatedEconomy1803.witnessPar 0
        ConstructiveDatedEconomy1803.witnessState).K = 5 / 4 := by
  refine ⟨by norm_num [DatedJointExistence.dividendPool,
      DatedJointExistence.witnessPar],
    ConstructiveDatedEconomy1803.witness_concrete.2.2.2,
    by norm_num [DatedJointExistence.dividendPool,
      DatedJointExistence.witnessPar,
      ConstructiveDatedEconomy1803.claimPrice,
      ConstructiveDatedEconomy1803.aggregateSaving,
      ConstructiveDatedEconomy1803.savingAmount,
      ConstructiveDatedEconomy1803.saveRate,
      ConstructiveDatedEconomy1803.income,
      ConstructiveDatedEconomy1803.nonLabourIncome,
      ConstructiveDatedEconomy1803.wage,
      ConstructiveDatedEconomy1803.labour,
      ConstructiveDatedEconomy1803.dividend,
      ConstructiveDatedEconomy1803.retained,
      ConstructiveDatedEconomy1803.profit,
      ConstructiveDatedEconomy1803.output,
      ConstructiveDatedEconomy1803.investment,
      ConstructiveDatedEconomy1803.witnessPar,
      ConstructiveDatedEconomy1803.witnessState],
    by norm_num [DatedJointExistence.sOf,
      DatedJointExistence.aggPatience,
      DatedJointExistence.focKappa,
      DatedJointExistence.witnessPar],
    by norm_num [ConstructiveDatedEconomy1803.successor,
      ConstructiveDatedEconomy1803.invK,
      ConstructiveDatedEconomy1803.investment,
      ConstructiveDatedEconomy1803.aggregateSaving,
      ConstructiveDatedEconomy1803.savingAmount,
      ConstructiveDatedEconomy1803.saveRate,
      ConstructiveDatedEconomy1803.income,
      ConstructiveDatedEconomy1803.nonLabourIncome,
      ConstructiveDatedEconomy1803.wage,
      ConstructiveDatedEconomy1803.labour,
      ConstructiveDatedEconomy1803.dividend,
      ConstructiveDatedEconomy1803.retained,
      ConstructiveDatedEconomy1803.profit,
      ConstructiveDatedEconomy1803.output,
      ConstructiveDatedEconomy1803.witnessPar,
      ConstructiveDatedEconomy1803.witnessState]⟩

end SuppliedOutcomeObstructions

#print axioms SuppliedOutcomeObstructions.stochastic_paths_not_pinned_NEGATIVE
#print axioms SuppliedOutcomeObstructions.label_not_earned_on_round2_evidence_NEGATIVE
#print axioms SuppliedOutcomeObstructions.price_semantics_NEGATIVE
