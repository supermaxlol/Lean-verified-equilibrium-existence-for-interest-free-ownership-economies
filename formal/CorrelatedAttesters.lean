/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import QuorumConsistency
import EvidenceGate
import OwnershipAMMAndConsensus

/-!
# Multiple attesters and correlated errors (Stage 1055)

**Status: PARTIAL.**

A finite probability space `Ω` with weights `μ ω ≥ 0` summing to one. `P A = ∑ ω ∈ A, μ ω`.

* `independent_all_wrong`: if `n` attesters err independently, each with probability `e`, all
  are wrong with probability `e^n`, which goes to zero for `e < 1` (`all_wrong_vanishes`).
* `common_error_floor` (NEGATIVE): if a common shock makes every attester wrong, a quorum is wrong
  with at least the probability of that shock, however many attesters there are. Adding attesters
  does not remove a shared error.

Built on earlier stages: Stage 539's `no_contradiction` (`quorum_consistent_539`): a strict
quorum never accepts contradictory events. Stage 428's `quorum_truth` (`quorum_truth_428`).
Stage 866's `aumann_agreement` (`aumann_866`): attesters with a common prior and common
knowledge of their posteriors cannot agree to disagree.

**Not claimed here.** A model of how errors are correlated. Only the two extremes are treated.
-/

namespace CorrelatedAttesters

open Finset BigOperators
open scoped Classical

theorem independent_all_wrong (e : ℝ) (n : ℕ) : ∏ _i ∈ Finset.range n, e = e ^ n := by simp

theorem all_wrong_vanishes {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) :
    Filter.Tendsto (fun n : ℕ => e ^ n) Filter.atTop (nhds 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1

theorem common_error_floor {Ω : Type*} [DecidableEq Ω] (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    {shock wrong : Finset Ω} (h : shock ⊆ wrong) : ∑ ω ∈ shock, μ ω ≤ ∑ ω ∈ wrong, μ ω :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => hμ ω

/-- Stage 539: a strict quorum never accepts contradictory events. -/
alias quorum_consistent_539 := QuorumConsistency.no_contradiction
/-- Stage 428: an honest quorum certifies only true events. -/
alias quorum_truth_428 := EvidenceGate.quorum_truth
/-- Stage 866: no agreeing to disagree. -/
alias aumann_866 := OwnershipAMMAndConsensus.AumannCore.aumann_agreement

/-- Composition (fix-brief alias round): `common_error_floor` composed with Stage 539's
`no_contradiction` (`quorum_consistent_539`), applied in the proof: the common-shock mass
is a floor for the wrong mass, and a strict quorum never accepts and rejects together. -/
theorem common_error_quorum_composition {Ω A : Type*} [DecidableEq Ω] [Fintype A]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) {shock wrong : Finset Ω} (h : shock ⊆ wrong)
    {k f : ℕ} {y no : A → Bool}
    (heq : (QuorumConsistency.Y y ∩ QuorumConsistency.N no).card ≤ f)
    (hk : Fintype.card A + f < 2 * k) :
    (∑ ω ∈ shock, μ ω ≤ ∑ ω ∈ wrong, μ ω) ∧
      ¬ (k ≤ (QuorumConsistency.Y y).card ∧ k ≤ (QuorumConsistency.N no).card) :=
  ⟨common_error_floor μ hμ h, quorum_consistent_539 heq hk⟩

/-- Witness for `common_error_quorum_composition`: `μ = ![1, 1]`, `shock = {0}`,
`wrong = {0, 1}`; three attesters, `k = 2`, `f = 0`, yes-votes `![true, true, false]`,
no-votes `![false, false, true]`; hypotheses checked and the composition applied. -/
theorem common_error_quorum_composition_witness :
    (∀ ω, 0 ≤ (![1, 1] : Fin 2 → ℝ) ω) ∧ ({0} : Finset (Fin 2)) ⊆ {0, 1} ∧
      (QuorumConsistency.Y ![true, true, false] ∩
        QuorumConsistency.N ![false, false, true]).card ≤ 0 ∧
      Fintype.card (Fin 3) + 0 < 2 * 2 ∧
      (∑ ω ∈ ({0} : Finset (Fin 2)), (![1, 1] : Fin 2 → ℝ) ω
        ≤ ∑ ω ∈ ({0, 1} : Finset (Fin 2)), (![1, 1] : Fin 2 → ℝ) ω) ∧
      ¬ (2 ≤ (QuorumConsistency.Y ![true, true, false]).card ∧
        2 ≤ (QuorumConsistency.N ![false, false, true]).card) := by
  refine ⟨fun ω => by fin_cases ω <;> norm_num, by decide, by decide, by norm_num, ?_⟩
  refine common_error_quorum_composition (Ω := Fin 2) (A := Fin 3)
    (shock := ({0} : Finset (Fin 2))) (wrong := ({0, 1} : Finset (Fin 2)))
    (k := 2) (f := 0) (y := ![true, true, false]) (no := ![false, false, true])
    (![1, 1] : Fin 2 → ℝ)
    (fun ω => by fin_cases ω <;> norm_num) (by decide) ?_ (by norm_num)
  rw [Nat.le_zero, Finset.card_eq_zero]
  ext x
  fin_cases x <;> simp [QuorumConsistency.Y, QuorumConsistency.N]

/-- NEGATIVE for `common_error_quorum_composition`: dropping the named hypothesis `hk`
(`Fintype.card A + f < 2 * k`) in the same model breaks quorum consistency: four attesters,
`k = 2`, `f = 0`, yes-votes `![true, true, false, false]` and no-votes
`![false, false, true, true]` accept and reject together, while `heq` still holds. -/
theorem common_error_quorum_composition_NEGATIVE :
    (QuorumConsistency.Y ![true, true, false, false] ∩
      QuorumConsistency.N ![false, false, true, true]).card ≤ 0 ∧
      2 ≤ (QuorumConsistency.Y ![true, true, false, false]).card ∧
      2 ≤ (QuorumConsistency.N ![false, false, true, true]).card := by
  decide

end CorrelatedAttesters

#print axioms CorrelatedAttesters.independent_all_wrong
#print axioms CorrelatedAttesters.all_wrong_vanishes
#print axioms CorrelatedAttesters.common_error_floor
#print axioms CorrelatedAttesters.quorum_consistent_539
#print axioms CorrelatedAttesters.quorum_truth_428
#print axioms CorrelatedAttesters.aumann_866
#print axioms CorrelatedAttesters.common_error_quorum_composition
#print axioms CorrelatedAttesters.common_error_quorum_composition_witness
#print axioms CorrelatedAttesters.common_error_quorum_composition_NEGATIVE
