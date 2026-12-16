/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import EscReplacementAndDistribution

/-!
# RetainedEarningsAndDistributionChoice (Stage 1573)

TEER roadmap 1517--1616, Stage 1573: `RetainedEarningsAndDistributionChoice`. Separate draft mirror, not integrated into the formal library. Overlap-audit class: BRIDGE (EXTENDS/NEW in audit). It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `EscReplacementAndDistribution.distributions_only_free` (imported from `EscReplacementAndDistribution`): it is the distribution bundle: distributions only from free cash, cash safety after distribution, and share-weighted totals. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: free cash `7`, distribution `2`, buffer need `1`, equal shares over two holders.

**NEGATIVE.** `share_sum_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: shares `1, 1` sum to `2` and the weighted total is `4`, not `2`.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `share_sum_dropped_NEGATIVE` above. Composition: the `headline` proof applies `EscReplacementAndDistribution.distributions_only_free`. Hollow test: the witness and NEGATIVE are stated in the headline model, not in a detached margin.

**Results.** `witnessBook`, `witnessLines`, `headline`, `share_sum_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `SurplusAllocation`, `allocationResidual`, `allocationResidual_eq_zero`, `allocationResidual_nonneg`, `allocations_le_of_residual_nonneg`; replaced `over_distribution_NEGATIVE` with `share_sum_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; `headline` statement unchanged.

**Supplied:** the hypotheses of `EscReplacementAndDistribution.distributions_only_free` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `EscReplacementAndDistribution`: `EscReplacementAndDistribution.distributions_only_free`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving the retained-earnings choice itself, rather than the distribution constraints at supplied lines.

**Not claimed.** No new proof of `EscReplacementAndDistribution.distributions_only_free`, no measured-economy claim, and no claim that the witness numbers are measurements.
-/

namespace RetainedEarningsAndDistributionChoice

/-- Headline bridge/interface corollary: applies
`EscReplacementAndDistribution.distributions_only_free` to the same objects. -/
theorem headline {P : Type*} {b : RecognisedReceipts.DatedBook P} {lines : ComputeFirmBudgetPath.Budget} {H : Type*} [inst : Fintype H] (α : H → ℝ) (h1 : (∀ (i : H), 0 ≤ α i)) (h2 : ∑ i, α i = 1) :
    ∀ (t : ℕ) (xs : List ℝ), 0 ≤ lines.distributions t → lines.distributions t ≤ (EscFinancedProject.escBudget b lines).freeCash t - FormationLedgerCore.bufferNeeded xs → lines.distributions t ≤ (EscFinancedProject.escBudget b lines).freeCash t ∧ FormationLedgerCore.CashSafe ((EscFinancedProject.escBudget b lines).freeCash t - lines.distributions t) xs ∧ ∑ i, α i * lines.distributions t = lines.distributions t ∧ ∀ (i : H), 0 ≤ α i * lines.distributions t :=
  (@EscReplacementAndDistribution.distributions_only_free P b lines H inst α h1 h2)
def witnessBook : RecognisedReceipts.DatedBook Unit :=
  ⟨(), (), 0, 0, fun _ => [], fun _ => DisputeFinality.init⟩

def witnessLines : ComputeFirmBudgetPath.Budget :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => 0, fun _ => 0, fun _ => 2, fun _ => 0, fun _ => 0, 10, 3⟩

/-- NEGATIVE (hypothesis drop): distribution shares `1` and `1`
over two holders break the shares-sum-to-one hypothesis, and the
share-weighted distribution total is `4`, not the distribution
`2`. -/
theorem share_sum_dropped_NEGATIVE :
    (¬ (∑ i : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) i) = 1) ∧
      (∑ i : Fin 2, (fun _ : Fin 2 => (1 : ℝ)) i
          * witnessLines.distributions 0)
        ≠ witnessLines.distributions 0 := by
  constructor <;> norm_num [witnessLines, Fin.sum_univ_two]

/-- Non-vacuity witness: opening cash `10`, reserve `3`, so free
cash `7` at date `0`; distribution `2` against a buffer need of
`1` from the obligation list `[-1]`, split equally over two
holders. `headline` gives the full distribution bundle. -/
theorem witness_concrete :
    witnessLines.distributions 0
        ≤ (EscFinancedProject.escBudget witnessBook witnessLines).freeCash 0 ∧
      FormationLedgerCore.CashSafe
        ((EscFinancedProject.escBudget witnessBook witnessLines).freeCash 0
          - witnessLines.distributions 0) [-1] ∧
      (∑ i : Fin 2, (fun _ : Fin 2 => (1 : ℝ) / 2) i
          * witnessLines.distributions 0)
        = witnessLines.distributions 0 ∧
      ∀ i : Fin 2, 0 ≤ (fun _ : Fin 2 => (1 : ℝ) / 2) i
        * witnessLines.distributions 0 := by
  have h := headline (P := Unit) (b := witnessBook)
    (lines := witnessLines) (H := Fin 2)
    (fun _ : Fin 2 => (1 : ℝ) / 2)
    (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_two])
  apply h 0 [-1]
  · norm_num [witnessLines]
  · norm_num [witnessLines, EscFinancedProject.escBudget,
      ComputeFirmBudgetPath.Budget.freeCash,
      ComputeFirmBudgetPath.Budget.cash,
      ComputeFirmBudgetPath.Budget.reserve,
      FormationLedgerCore.bufferNeeded]

end RetainedEarningsAndDistributionChoice

#print axioms RetainedEarningsAndDistributionChoice.witnessBook
#print axioms RetainedEarningsAndDistributionChoice.witnessLines
#print axioms RetainedEarningsAndDistributionChoice.headline
#print axioms RetainedEarningsAndDistributionChoice.share_sum_dropped_NEGATIVE
#print axioms RetainedEarningsAndDistributionChoice.witness_concrete
