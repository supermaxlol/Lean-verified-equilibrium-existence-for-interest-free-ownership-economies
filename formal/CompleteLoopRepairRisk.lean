/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopOneChain
import CompleteLoopDisturbanceLaw
import StochasticComputeSolvency

namespace CompleteLoopRepairRisk

open MeasureTheory Finset OWRV.InfiniteSurvival
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure
  CompleteLoopDisturbanceLaw

/-! ## One date: the cost, the levy and the repair -/

/-- **The realised cost of repair.** After disturbance `d` the institution
has to pay this date's administration and hold the next date's in reserve.
The cost is what its own disturbed budget leaves uncovered. -/
def repairCost (x : InstitutionalState) (d : Disturbance) : ℕ :=
  2 * adminCost (disturbedState x d) - (disturbedState x d).budget

/-- The full repair with a levy of `f`: the Stage 1862 maintenance action,
funded by `f` in place of four times the cost, with governance restored to
the starting arrangement of `x0`. -/
def fullRepair (x0 x : InstitutionalState) (f : ℕ) : GovernanceAction :=
  { maintenanceAction x with funding := f, restoreGov := some x0.gov }

/-- The failed repair: the levy is spent, nothing is restored, and the
facility the financing gate needs is not staffed (Stage 1862's facility
withdrawal on top of the date's own disturbance). -/
def failedStep (x : InstitutionalState) (f : ℕ) (d : Disturbance) : InstitutionalState :=
  successorState (disturbedState x d) { idleAction with funding := f }
    Disturbance.facilityWithdrawn

/-- **One date.** The repair goes through exactly when the levy covers the
realised cost. -/
def riskStep (x0 x : InstitutionalState) (f : ℕ) (d : Disturbance) : InstitutionalState :=
  if repairCost x d ≤ f then successorState x (fullRepair x0 x f) d else failedStep x f d

/-- `x` keeps the charter of `x0`: only the date, the governance in place,
the condition of the evidence, the proposed archive, the common standard,
the facility, the budget and the costs may differ. -/
def SameCharter (x0 x : InstitutionalState) : Prop :=
  ∃ t g i v o sa st F b cv ca cp cm, x = { x0 with
    time := t, gov := g,
    evidence := { x0.evidence with integrity := i, verification := v, observedAt := o },
    successorArchive := sa, standard := st, facilities := F, budget := b,
    costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm }

theorem sameCharter_refl (x0 : InstitutionalState) : SameCharter x0 x0 :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem sameCharter_disturbed {x0 x : InstitutionalState} (h : SameCharter x0 x)
    (d : Disturbance) : SameCharter x0 (disturbedState x d) := by
  obtain ⟨t, g, i, v, o, sa, st, F, b, cv, ca, cp, cm, rfl⟩ := h
  cases d <;> exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem sameCharter_failed {x0 x : InstitutionalState} (h : SameCharter x0 x) (f : ℕ)
    (d : Disturbance) : SameCharter x0 (failedStep x f d) := by
  obtain ⟨t, g, i, v, o, sa, st, F, b, cv, ca, cp, cm, hx⟩ := sameCharter_disturbed h d
  unfold failedStep
  rw [hx]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem sameCharter_full {x0 x : InstitutionalState} (h : SameCharter x0 x) (f : ℕ)
    (d : Disturbance) : SameCharter x0 (successorState x (fullRepair x0 x f) d) := by
  obtain ⟨t, g, i, v, o, sa, st, F, b, cv, ca, cp, cm, hx⟩ := sameCharter_disturbed h d
  unfold successorState
  rw [hx]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

theorem sameCharter_step {x0 x : InstitutionalState} (h : SameCharter x0 x) (f : ℕ)
    (d : Disturbance) : SameCharter x0 (riskStep x0 x f d) := by
  unfold riskStep
  split_ifs
  exacts [sameCharter_full h f d, sameCharter_failed h f d]

/-- A viable charter, with everything renewed at any date and a budget that
covers the costs, is viable. -/
theorem renewed_viable {x0 : InstitutionalState} (hx0 : InstitutionalViability x0) (t : Time)
    {b cv ca cp cm : ℕ} (hb : cv + ca + cp + cm ≤ b) :
    InstitutionalViability { x0 with
      time := t, evidence := renewEvidence x0.evidence t,
      successorArchive := x0.archive ++ [x0.amendment.newRulebook],
      standard := ⟨x0.spec.rulebook.version, x0.spec.rulebook.requireVerified⟩,
      facilities := [canonicalFacility], budget := b,
      costVerification := cv, costAudit := ca, costAppeal := cp, costMaintenance := cm } := by
  obtain ⟨hev, hauth, happ, hrev, hacc⟩ := hx0
  obtain ⟨hcov, hno, hsep, hverif, hinter, hgamma, hbudget⟩ := hauth
  have hvalid := hrev.2.1
  have harchiveEq : x0.successorArchive = x0.archive ++ [x0.amendment.newRulebook] :=
    hvalid.2.2.2.2.2.2.2.2
  refine ⟨⟨provenanceSound_renew hev.1 _, admissible_renew hev.2 _⟩,
    ⟨hcov, hno, hsep, independentVerification_renew hverif _, interoperable_realign hinter,
      hgamma, hb⟩, happ, ⟨⟨[x0.amendment.newRulebook], rfl⟩, ?_, ?_⟩,
    canonical_path_eligible_verifiedA, alternativePathResilience1835_PARTIAL.1,
    ⟨2, by simp, by decide⟩, witness_1836.2.1⟩
  · show ValidAmendmentProcedure _ _ _ (x0.archive ++ [x0.amendment.newRulebook]) _
    rw [← harchiveEq]; exact hvalid
  · obtain ⟨rb, hrb, hversion⟩ := hrev.2.2
    exact ⟨rb, by rwa [harchiveEq] at hrb, hversion⟩

/-- **A covered repair restores the institution (PROVED)**, from any state
with the starting charter, an institution that failed earlier included. -/
theorem covered_viable {x0 x : InstitutionalState} (hx0 : InstitutionalViability x0)
    (h : SameCharter x0 x) {f : ℕ} {d : Disturbance} (hf : repairCost x d ≤ f) :
    InstitutionalViability (successorState x (fullRepair x0 x f) d) := by
  unfold repairCost at hf
  obtain ⟨t, g, i, v, o, sa, st, F, b, cv, ca, cp, cm, hx⟩ := sameCharter_disturbed h d
  unfold successorState
  rw [hx] at hf ⊢
  refine renewed_viable hx0 (t + 1) ?_
  simp only [adminCost] at hf ⊢
  show cv + ca + cp + cm ≤ b + f - (cv + ca + cp + cm)
  omega

/-- The financing route is open when the market-access route through the
financing registration gate is approved (the first leg of `KAccess`,
Stage 1833). -/
def FinancingOpen (x : InstitutionalState) : Prop :=
  PathEligible canonicalNetwork (canonicalOutcomeVerifiedA x.facilities) 0 8

/-- **A failed repair closes financing (PROVED).** The gate is critical
(Stage 1834), so without its facility no route to the market is left. -/
theorem failed_closes (x : InstitutionalState) (f : ℕ) (d : Disturbance) :
    ¬ FinancingOpen (failedStep x f d) :=
  critical_failure_blocks_eligibility witness_1836.2.1
    (show canonicalOutcomeVerifiedA [] 7 ≠ GateOutcome.approved by decide)

theorem viable_open {x : InstitutionalState} (h : InstitutionalViability x) : FinancingOpen x :=
  h.2.2.2.2.1

/-- A failed repair leaves too little money for the next date's
administration, whatever happens to the facility. -/
theorem failed_budget {x : InstitutionalState} {f : ℕ} {d : Disturbance}
    (hf : ¬ repairCost x d ≤ f) :
    (failedStep x f d).budget < adminCost (failedStep x f d) := by
  unfold repairCost at hf
  show (disturbedState x d).budget + f - adminCost (disturbedState x d)
    < adminCost (disturbedState x d)
  omega

/-- **Repair succeeds exactly when the levy covers the realised cost, and
financing is open exactly then (PROVED).** -/
theorem repair_iff {x0 x : InstitutionalState} (hx0 : InstitutionalViability x0)
    (h : SameCharter x0 x) (f : ℕ) (d : Disturbance) :
    (InstitutionalViability (riskStep x0 x f d) ↔ repairCost x d ≤ f) ∧
      (FinancingOpen (riskStep x0 x f d) ↔ repairCost x d ≤ f) := by
  unfold riskStep
  split_ifs with hf
  · have hv := covered_viable hx0 h hf
    exact ⟨iff_of_true hv hf, iff_of_true (viable_open hv) hf⟩
  · have hc := failed_closes x f d
    exact ⟨iff_of_false (fun hv => hc (viable_open hv)) hf, iff_of_false hc hf⟩

/-! ## The state on histories -/

/-- A levy rule: the amount set at a history, newest shock first, knowing
the state there, before the next shock is drawn. -/
abbrev LevyRule (S : Type*) := List S → InstitutionalState → ℕ

section Histories

variable {S : Type*} (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)

/-- **The institution on the tree of histories.** -/
def stateAt : List S → InstitutionalState
  | [] => x0
  | s :: h => riskStep x0 (stateAt h) (f h (stateAt h)) (e s)

/-- The levy covers the cost of shock `s` after history `h`. -/
def Covered (h : List S) (s : S) : Prop :=
  repairCost (stateAt e x0 f h) (e s) ≤ f h (stateAt e x0 f h)

instance (h : List S) (s : S) : Decidable (Covered e x0 f h s) :=
  inferInstanceAs (Decidable (_ ≤ _))

/-- Every repair along the history went through. -/
def Unbroken : List S → Prop
  | [] => True
  | s :: h => Covered e x0 f h s ∧ Unbroken h

instance decUnbroken : DecidablePred (Unbroken e x0 f)
  | [] => inferInstanceAs (Decidable True)
  | _ :: h => haveI := decUnbroken h; inferInstanceAs (Decidable (_ ∧ _))

variable {e x0 f}

theorem stateAt_charter (h : List S) : SameCharter x0 (stateAt e x0 f h) := by
  induction h with
  | nil => exact sameCharter_refl x0
  | cons s h ih => exact sameCharter_step ih _ _

/-- **At every history: the institution is viable, and financing is open,
exactly when the last repair was covered (PROVED).** A failure lasts until
a later levy covers the cost. -/
theorem viable_cons_iff (hx0 : InstitutionalViability x0) (h : List S) (s : S) :
    (InstitutionalViability (stateAt e x0 f (s :: h)) ↔ Covered e x0 f h s) ∧
      (FinancingOpen (stateAt e x0 f (s :: h)) ↔ Covered e x0 f h s) :=
  repair_iff hx0 (stateAt_charter h) _ _

/-- The dates up to `n` are all viable exactly when no repair failed. -/
theorem unbroken_iff (hx0 : InstitutionalViability x0) (ω : ℕ → S) (n : ℕ) :
    Unbroken e x0 f (prefixList n ω) ↔
      ∀ t ≤ n, InstitutionalViability (stateAt e x0 f (prefixList t ω)) := by
  induction n with
  | zero =>
    refine iff_of_true trivial fun t ht => ?_
    obtain rfl := Nat.le_zero.mp ht
    exact hx0
  | succ n ih =>
    show Covered e x0 f (prefixList n ω) (ω n) ∧ Unbroken e x0 f (prefixList n ω) ↔ _
    rw [ih, ← (viable_cons_iff hx0 _ _).1]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases Nat.le_succ_iff.mp ht with h | rfl
      exacts [h2 t h, h1]
    · exact fun h => ⟨h (n + 1) le_rfl, fun t ht => h t (Nat.le_succ_of_le ht)⟩

end Histories

end CompleteLoopRepairRisk
