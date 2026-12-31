import CommonEconomicOntology
import VotingRulesOnMenu
import Mathlib

/-!
# Institutional authority as a representation of ownership

Ownership positions and institutional authority are distinct coordinates.
A supplied voting rule maps normalised ownership shares into voting weights.
Proportional, equal, capped and threshold rules are separate instances of
that mapping. No universal identification of ownership and authority is
assumed.
-/

noncomputable section

namespace CommonInstitutionalAuthority

open CommonEconomicOntology
open VotingRulesOnMenu

variable {Holder Object Right Date : Type*}
  [Fintype Holder] [DecidableEq Holder]

/-- Apply an institutional voting rule to the canonical ownership register. -/
def authorityWeights
    (rule : VotingRule Holder)
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) : Holder → ℝ :=
  rule.weights (ownershipShare r o k t)

/-- Non-negative ownership positions induce non-negative authority weights
under every voting rule whose weights preserve non-negativity. -/
theorem authorityWeights_nonneg
    (rule : VotingRule Holder)
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date)
    (hTotal : 0 < registeredTotal r o k t)
    (hPosition : ∀ i, 0 ≤ r.position i o k t) :
    ∀ i, 0 ≤ authorityWeights rule r o k t i := by
  intro i
  apply rule.weights_nonneg
  intro j
  exact ownershipShare_nonneg r o k t j (hPosition j) hTotal

/-- Equal voting assigns one unit of authority to every holder,
independently of their ownership position. -/
def equalRule (quota : ℝ) : VotingRule Holder where
  weights := fun _ _ => 1
  quota := quota
  weights_nonneg := by
    intro x hx i
    norm_num

/-- Threshold voting assigns authority according to whether a holder's
normalised ownership share reaches the constitutional threshold. -/
def thresholdRule (threshold quota : ℝ) : VotingRule Holder where
  weights := fun x i => if threshold ≤ x i then 1 else 0
  quota := quota
  weights_nonneg := by
    intro x hx i
    split <;> norm_num

/-- Proportional voting is the existing majority rule applied to the
canonical ownership share vector. -/
theorem proportional_authority_is_ownership_share
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (i : Holder) :
    authorityWeights (majorityRule : VotingRule Holder) r o k t i =
      ownershipShare r o k t i := rfl

/-- Equal voting is constant across ownership registers. -/
theorem equal_authority_independent_of_ownership
    (r₁ r₂ : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (i : Holder) (quota : ℝ) :
    authorityWeights (equalRule (Holder := Holder) quota) r₁ o k t i =
      authorityWeights (equalRule (Holder := Holder) quota) r₂ o k t i := by
  rfl

/-- Capped voting is the capped transformation of canonical ownership shares. -/
theorem capped_authority_from_ownership
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (i : Holder)
    (cap quota : ℝ) :
    authorityWeights (cappedRule (I := Holder) cap quota) r o k t i =
      min (ownershipShare r o k t i) (max cap 0) := rfl

/-- Threshold authority depends on the threshold classification of ownership,
not on an identification of authority with ownership itself. -/
theorem threshold_authority_from_ownership
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date) (i : Holder)
    (threshold quota : ℝ) :
    authorityWeights (thresholdRule (Holder := Holder) threshold quota)
      r o k t i =
        if threshold ≤ ownershipShare r o k t i then 1 else 0 := rfl

/-- If two ownership registers place every holder on the same side of a
given threshold, they induce the same threshold voting weights. -/
theorem threshold_authority_stable_under_same_classification
    (r₁ r₂ : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date)
    (threshold quota : ℝ)
    (hClass : ∀ i,
      (threshold ≤ ownershipShare r₁ o k t i) ↔
      (threshold ≤ ownershipShare r₂ o k t i)) :
    authorityWeights (thresholdRule (Holder := Holder) threshold quota)
        r₁ o k t =
      authorityWeights (thresholdRule (Holder := Holder) threshold quota)
        r₂ o k t := by
  funext i
  simp [authorityWeights, thresholdRule, hClass i]

/-- Collective constitutional comparison induced by a voting rule applied
to the canonical ownership register. This keeps the ownership state as the
source of shares and the institutional rule as a separate transformation. -/
def authorityBeats
    (rule : VotingRule Holder)
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date)
    (pay : ComputeConstitutionalAmendments.Constitution → Holder → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution) : Prop :=
  ∃ S : Finset Holder,
    VotingPower.Decisive (authorityWeights rule r o k t) rule.quota S ∧
      ∀ i ∈ S, pay c i < pay c' i

/-- The ontology-level collective decision is exactly the existing
VotingRulesOnMenu decision evaluated at the canonical ownership shares.
This is the first recovery theorem connecting the common ownership register
to an existing institutional governance relation. -/
theorem authority_beats_iff_legacy_beats
    (rule : VotingRule Holder)
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date)
    (pay : ComputeConstitutionalAmendments.Constitution → Holder → ℝ)
    (c' c : ComputeConstitutionalAmendments.Constitution) :
    authorityBeats rule r o k t pay c' c ↔
      VotingRulesOnMenu.Beats rule pay
        (ownershipShare r o k t) c' c := by
  rfl

/-- If a constitution is unbeaten under the legacy rule at the canonical
ownership shares, it is unbeaten under the ontology-level authority map. -/
theorem authority_unbeaten_iff_legacy
    (rule : VotingRule Holder)
    (r : OwnershipRegister Holder Object Right Date)
    (o : Object) (k : Right) (t : Date)
    (pay : ComputeConstitutionalAmendments.Constitution → Holder → ℝ)
    (menu : Finset ComputeConstitutionalAmendments.Constitution)
    (c : ComputeConstitutionalAmendments.Constitution) :
    (c ∈ menu ∧ ∀ c' ∈ menu, ¬ authorityBeats rule r o k t pay c' c) ↔
      VotingRulesOnMenu.Unbeaten rule pay (ownershipShare r o k t) menu c := by
  rfl

end CommonInstitutionalAuthority
