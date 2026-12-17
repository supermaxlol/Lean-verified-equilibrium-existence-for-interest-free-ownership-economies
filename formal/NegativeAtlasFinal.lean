/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import SuppliedPrimitiveAudit1028
import GlobalAssumptionAndDependencyAudit
import WholeDomainSuccessorClosure

/-!
# NEGATIVE atlas, final (Stage 1752)

Integrated in v2.34. Base is v2.33 through
Stage 1666 plus integrated stages 1667--1725 in this directory. Verdicts
for Stages 1726--1748 (extension/scope/generality) were not in evidence
when this block was drafted, so no stage here certifies them closed.
Kill criterion throughout: a coordinate that is supplied, residual, or
uncertified makes the relevant label PARTIAL; unidentified tuples are
never conjoined to manufacture completeness. This file imports no
Integrated stage; exact base module/theorem reuse is recorded in
`OVERLAP_AUDIT_1749_1758.md`.

**Headline.** `negative_atlas_final` conjoins three load-bearing
negatives that bound the final capstone, chosen to complement (not
repeat) Stage 1713's feasible-not-selected / capture / constant-share
atlas: (i) the `lam = 1` boundary -- two stationary equilibria, same
aggregates, different splits, so `lam < 1` cannot be dropped
(base `SuppliedPrimitiveAudit1028.lambda_one_boundary_NEGATIVE`);
(ii) the hidden-assumption ledger fails the closure audit
(base `GlobalAssumptionAndDependencyAudit.hidden_assumption_NEGATIVE`);
(iii) a two-cycle dependency has no ranking
(base `GlobalAssumptionAndDependencyAudit.cycle_no_rank_NEGATIVE`).
Each blocks a distinct overclaim: uniqueness at the boundary,
one-hop audit certification, and circular justification.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Valid economy with two household types; audit ledgers; dependency cycle | Supplied (base exhibits / hypotheses) |
| The three negative legs | Derived in-proof from named base theorems |
| Any positive completeness claim for Stages 1667--1758 | Not claimed; these negatives bound it |

**NEGATIVE.** The headline itself; `cycle_no_rank_NEGATIVE` restated.

**Non-vacuity.** Kernel nonempty: the negatives coexist with an
inhabited viability kernel.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the headline at the concrete two-type economy defined in this file, with validity discharged field by field and distinct types `0` and `1`. Strict NEGATIVE is OPEN: the second and third headline legs are unconditional, and no concrete invalid economy was found where the stationary non-uniqueness leg fails, so dropping validity or distinctness is not known to falsify a leg. No hollow leg identified in the headline conclusion.

**Status: PROVED as stated (COMPOSE of negatives); proves no
positive equilibrium claim.**
-/

namespace NegativeAtlasFinal

/-- **Headline (COMPOSE).** Boundary non-uniqueness, hidden-gap audit
failure, and unrankable dependency cycle in one statement. -/
theorem negative_atlas_final
    {I : Type*} [Fintype I] {e : ProductiveOwnershipEconomy I}
    (V : e.Valid) {k l : I} (hkl : k ≠ l) :
    (∃ K L w r γ : ℝ, ∃ ℓ y y' : I → ℝ,
      ({ e with lam := 1 } :
        ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y ∧
      ({ e with lam := 1 } :
        ProductiveOwnershipEconomy I).Stationary K L w r γ ℓ y' ∧
      y ≠ y') ∧
    GlobalAssumptionAndDependencyAudit.ledgerAuditPass
        GlobalAssumptionAndDependencyAudit.hiddenLedger 10 = false ∧
    ¬ ∃ (rank : Nat → Nat), rank 2 < rank 1 ∧ rank 1 < rank 2 :=
  ⟨SuppliedPrimitiveAudit1028.lambda_one_boundary_NEGATIVE V hkl,
    GlobalAssumptionAndDependencyAudit.hidden_assumption_NEGATIVE.2.2.2.2,
    GlobalAssumptionAndDependencyAudit.cycle_no_rank_NEGATIVE⟩

theorem cycle_no_rank_NEGATIVE :
    ¬ ∃ (rank : Nat → Nat), rank 2 < rank 1 ∧ rank 1 < rank 2 :=
  GlobalAssumptionAndDependencyAudit.cycle_no_rank_NEGATIVE

theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧ s0.K = 1 ∧ s0.Kc = 1 := by
  obtain ⟨par, menu, b, s0, hker, -, hK, hKc⟩ :=
    WholeDomainSuccessorClosure.kernel_nonempty_witness
  exact ⟨par, menu, b, s0, hker, hK, hKc⟩



/-- Concrete two-type economy for the strict witness: equal
masses and shares `1/2`, unit productivity and capital, and
the same scalar parameters as the base one-type witness. -/
noncomputable def headlineWitnessEconomy :
    ProductiveOwnershipEconomy (Fin 2) where
  μ := fun _ => 1 / 2
  φ := fun _ => 1
  m := fun _ => 0
  κ := fun _ => 1
  i0 := 0
  A := 1
  α := 1 / 2
  δ := 1 / 2
  s := 1 / 2
  lam := 1 / 2
  g := 0
  K0 := 1
  x0 := fun _ => 1 / 2

theorem headlineWitnessEconomy_valid :
    headlineWitnessEconomy.Valid where
  hμ := fun _ => by norm_num [headlineWitnessEconomy]
  hm := fun _ => by norm_num [headlineWitnessEconomy]
  hφ := fun _ => by norm_num [headlineWitnessEconomy]
  hκ := fun _ => by norm_num [headlineWitnessEconomy]
  hα := by norm_num [headlineWitnessEconomy]
  hα1 := by norm_num [headlineWitnessEconomy]
  hA := by norm_num [headlineWitnessEconomy]
  hm0 := by norm_num [headlineWitnessEconomy]
  hμ0 := by norm_num [headlineWitnessEconomy]
  hδ := by norm_num [headlineWitnessEconomy]
  hδ1 := by norm_num [headlineWitnessEconomy]
  hs := by norm_num [headlineWitnessEconomy]
  hs1 := by norm_num [headlineWitnessEconomy]
  hl0 := by norm_num [headlineWitnessEconomy]
  hl1 := by norm_num [headlineWitnessEconomy]
  hg := by norm_num [headlineWitnessEconomy]
  hdg := by norm_num [headlineWitnessEconomy]
  hK0 := by norm_num [headlineWitnessEconomy]
  hx0 := ⟨fun _ => by norm_num [headlineWitnessEconomy], by
    norm_num [headlineWitnessEconomy, Fin.sum_univ_two]⟩

/-- **Strict headline witness.** Headline applied at the
concrete two-type `headlineWitnessEconomy`, with validity
discharged field by field and distinct types `0` and `1`. -/
theorem headline_witness :
    (∃ K L w r γ : ℝ, ∃ ℓ y y' : Fin 2 → ℝ,
      ({ headlineWitnessEconomy with lam := 1 } :
        ProductiveOwnershipEconomy (Fin 2)).Stationary
          K L w r γ ℓ y ∧
      ({ headlineWitnessEconomy with lam := 1 } :
        ProductiveOwnershipEconomy (Fin 2)).Stationary
          K L w r γ ℓ y' ∧
      y ≠ y') ∧
    GlobalAssumptionAndDependencyAudit.ledgerAuditPass
        GlobalAssumptionAndDependencyAudit.hiddenLedger 10 = false ∧
    ¬ ∃ (rank : Nat → Nat), rank 2 < rank 1 ∧ rank 1 < rank 2 :=
  negative_atlas_final headlineWitnessEconomy_valid
    (by norm_num : (0 : Fin 2) ≠ 1)

end NegativeAtlasFinal

#print axioms NegativeAtlasFinal.negative_atlas_final
#print axioms NegativeAtlasFinal.cycle_no_rank_NEGATIVE
#print axioms NegativeAtlasFinal.witness_concrete
#print axioms NegativeAtlasFinal.headlineWitnessEconomy_valid
#print axioms NegativeAtlasFinal.headline_witness
