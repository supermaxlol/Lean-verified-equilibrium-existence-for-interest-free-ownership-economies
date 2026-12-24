/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeJoin
import PublicGovernanceCapacity1875
import AccessTrap

/-!
# Who pays for the institution, and what keeps it in order

Stages 1861 to 1864 and 1951 prove that a repaired institution stays in order. They say
what they leave out: shocks beyond eight named ones, new rules, the feedback on the people
who seek access, and where the money comes from. Stages 1812, 1871 and 1875 leave the money
open too. This file adds each to what the core has.

## Results

- `households_pay` (**PROVED**): at every node with a next one, what the households owe is
  administration, the institution's stock and what a shock destroyed, less the stock it
  had. No household owes more than it has.
- `checkers_paid` (**PROVED**): verification, audit, appeals and upkeep are paid in full at
  a date whose repair is covered, and the capacity Stage 1875 asks for is then there.
- `any_shock` (**PROVED**): no list of shocks is needed. Whatever happens to the date, the
  people in office, the evidence, the proposed archive, the standard, the facility, the
  money and the costs, one covered repair puts the institution in order. `any_path` is the
  same for every date of any run of such shocks.
- `new_rules_inside` (**PROVED**): an institution in order that adopts the next rulebook is
  in order again when the new rules keep the scope and accept the origin of the evidence,
  the next amendment follows the procedure, and appeals under the new rules are answered.
- `person_stays_in` (**PROVED**): with the institution in the state, a person above the
  threshold keeps access while no repair fails.

## Witness and NEGATIVE

- `new_rules_witness`: the older chain's institution adopts its second rulebook.
- `charter_NEGATIVE`: a shock that gives one office every power is outside the list of
  `any_shock`. No action of Stage 1862 repairs it, at any cost.
- `open_case_NEGATIVE`: rules of another version, while a case decided under the old ones is
  open. The institution is out of order, whatever else is done. So open cases have to be
  closed, or decided again under the new rules, before the change.
- `one_closure_NEGATIVE`: one budget cut closes financing for one date. The institution is
  in order from the next date on for good. A person at the threshold never gets back in.
  So a rule that keeps institutions in order does not keep people in.

## Limits

- `households_pay` books the cost of collecting the levy as administration. It has no cost
  of its own. Who complies is in `CheckingAndMoving` and `PriceOfAccess`.
- The levy of a repair is set before the shock is known. When it is too small the repair
  fails. That is `CompleteLoopRepairRisk`.
- The person of `person_stays_in` puts back a given part of output.
- The offices in the charter are not repaired here. Who may repair them is a question about
  law.
-/

namespace InstitutionStaysIn

open Finset Filter
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopVoteTreeHouse CompleteLoopVoteTree
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CompleteLoopNodeRange CompleteLoopVoteTreeJoin
open CompleteLoopTreeRangeInfinite (ich ipar_ich)

universe u

/-! ## Who pays -/

section Money

variable {St : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ}
  {D : VData I κ J} {u c : ℝ} {z : Plan (IHist St)} {a : I → IHist St → ℝ}

/-- **The households pay for the institution (PROVED).** What they owe at a node, in units of
administration at that node's price, is what the institution uses and holds at the next
date, whichever shock comes, less what it held. And nobody owes more than it has. -/
theorem households_pay (hP : ∀ h s, 0 < P h s) {n : IHist St}
    (h : NodeLinks ((onTree e x0 f P D u).full c) z a n) (s : St) :
    ∑ j, owes ((onTree e x0 f P D u).full c) z a n j
      = ((paidAdmin (stateAt e x0 f (ihl n)) (levyAt e x0 f (ihl n)) (e s) : ℝ)
          + (stateAt e x0 f (ihl (ich n s))).budget + cutLoss (stateAt e x0 f (ihl n)) (e s)
          - (stateAt e x0 f (ihl n)).budget)
        * (u * yN ((onTree e x0 f P D u).full c) plain z n) ∧
    ∀ j, owes ((onTree e x0 f P D u).full c) z a n j
      < gross ((onTree e x0 f P D u).full c) z a n j := by
  constructor
  · rw [h.dues.2.1]
    obtain ⟨s', hs, h1⟩ := levy_split (e := e) (x0 := x0) (f := f) (infinite_follows hP)
      (u * yN ((onTree e x0 f P D u).full c) plain z n) (show (itree St).par (ich n s) = some n from ipar_ich n s)
    rw [ihl_ich] at hs
    obtain rfl : s = s' := (List.cons.inj hs).1
    have h2 : ((onTree e x0 f P D u).full c).lam n = levyAt e x0 f (ihl n) * u := rfl
    rw [h2]
    linarith
  · intro j
    have h1 := h.dues.2.2 j
    have h2 := h.saving j
    have h3 : 0 < (nums ((onTree e x0 f P D u).full c) plain z).1 n
        * ain (frame ((onTree e x0 f P D u).full c) fun j =>
            CrraGeneralSigma.crraUtility (((onTree e x0 f P D u).full c).σ j)) j (a j) n
        + (nums ((onTree e x0 f P D u).full c) plain z).2 j n - a j n := h2.2
    linarith [h2.1]

end Money

/-- **The checkers are paid (PROVED).** When a repair is covered, the four costs of the
institution are paid in full and one more round of them is in hand. So whatever Stage 1875
requires within one round, with a cost of revision above zero, is feasible. -/
theorem checkers_paid {x0 x : InstitutionalState} {f : ℕ} {d : Disturbance}
    (h : repairCost x d ≤ f) :
    paidAdmin x f d = adminCost (disturbedState x d) ∧
    adminCost (disturbedState x d) ≤ (riskStep x0 x f d).budget ∧
    ∀ (staff : ℕ) (r : GovernanceRequirements),
      r.implementCost + r.monitorCost + r.reviseCost ≤ adminCost (disturbedState x d) →
      r.staffNeeded ≤ staff → 0 < r.reviseCost →
      GovernanceFeasible ⟨(riskStep x0 x f d).budget, staff⟩ r := by
  have h1 : adminCost (disturbedState x d) ≤ (riskStep x0 x f d).budget := by
    rw [budget_riskStep]
    unfold repairCost at h
    omega
  exact ⟨paid_of_covered h, h1, fun staff r hr hs hp => ⟨hr.trans h1, hs, hp⟩⟩

/-! ## Any shock -/

/-- **Any shock (PROVED).** `y` is any state with the charter of `x0`. How it came about does
not matter. A repair whose funds cover two rounds of the costs in `y`, less what is left in
the budget, puts it in order. -/
theorem any_shock {x0 y : InstitutionalState} (hx0 : InstitutionalViability x0)
    (h : SameCharter x0 y) {f : ℕ} (hf : 2 * adminCost y - y.budget ≤ f) :
    InstitutionalViability (successorState y (fullRepair x0 y f) Disturbance.none) :=
  covered_viable hx0 h hf

/-- The institution along a run of shocks `g`, each repaired in full. -/
def run (x0 : InstitutionalState) (g : ℕ → InstitutionalState → InstitutionalState) :
    ℕ → InstitutionalState
  | 0 => x0
  | t + 1 => successorState (g t (run x0 g t))
      (fullRepair x0 (g t (run x0 g t)) (2 * adminCost (g t (run x0 g t)))) Disturbance.none

/-- **Any run of shocks (PROVED).** The shocks may depend on the date and the state. They
only have to leave the charter alone. -/
theorem any_path {x0 : InstitutionalState} (hx0 : InstitutionalViability x0)
    {g : ℕ → InstitutionalState → InstitutionalState}
    (hg : ∀ t x, SameCharter x0 x → SameCharter x0 (g t x)) (t : ℕ) :
    InstitutionalViability (run x0 g t) := by
  have hc : ∀ t, SameCharter x0 (run x0 g t) := by
    intro t
    induction t with
    | zero => exact sameCharter_refl x0
    | succ t ih => exact sameCharter_full (hg t _ ih) _ Disturbance.none
  cases t with
  | zero => exact hx0
  | succ t => exact any_shock hx0 (hg t _ (hc t)) (Nat.sub_le _ _)

/-- **NEGATIVE: the charter (PROVED).** Give one of the five offices every power. Then no
action, with any funds, and no later shock leads to an institution in order. -/
theorem charter_NEGATIVE (x : InstitutionalState) {i : Institution} (hi : i ∈ canonicalHolders)
    (h : HoldsAllPowers x.matrix i) (α : GovernanceAction) (d : Disturbance) :
    ¬ InstitutionalViability (successorState x α d) := by
  intro hv
  refine hv.2.1.2.1 i hi ?_
  have : (successorState x α d).matrix = x.matrix := by cases d <;> rfl
  rw [this]; exact h

/-- Such a charter exists. -/
theorem one_office : HoldsAllPowers
    ⟨[(bank, Power.observation), (bank, Power.recording), (bank, Power.recognition), (bank, Power.verification), (bank, Power.authorization),
      (bank, Power.enforcement), (bank, Power.appeal), (bank, Power.audit),
      (bank, Power.amendment)]⟩ bank := by
  intro p; cases p <;> decide

/-! ## New rules -/

/-- The institution `x` after it adopts the rulebook `rb` at date `t`, proposes the
amendment `am` next and answers the appeal `ap`. -/
def adopt (x : InstitutionalState) (rb : Rulebook) (am : AmendmentProposal) (t : Time)
    (ap : Appeal) (ex co : EvidenceRecord) (rev : Institution) (rt bd : Time) :
    InstitutionalState :=
  { x with
    time := t, evidence := renewEvidence x.evidence t, facilities := [canonicalFacility]
    archive := x.successorArchive, amendment := am
    successorArchive := x.successorArchive ++ [am.newRulebook]
    standard := ⟨rb.version, rb.requireVerified⟩
    spec := { x.spec with rulebook := rb }
    financingSpec := { x.financingSpec with rulebook := rb }
    appeal := ap, examined := ex, corrected := co, reviewer := rev, reviewDecidedAt := rt
    reviewBound := bd }

/-- **New rules inside the set (PROVED).** -/
theorem new_rules_inside {x : InstitutionalState} (hx : InstitutionalViability x) {rb : Rulebook}
    {am : AmendmentProposal} {t : Time} {ap : Appeal} {ex co : EvidenceRecord} {rev : Institution}
    {rt bd : Time} (hin : rb ∈ x.successorArchive)
    (hscope : rb.requiredScope = x.spec.rulebook.requiredScope)
    (horig : x.evidence.provenance.origin ∈ rb.authorisedOrigins)
    (ham : ValidAmendmentProcedure x.gov x.matrix x.successorArchive
      (x.successorArchive ++ [am.newRulebook]) am)
    (hap : MeaningfulAppeal { x.spec with rulebook := rb } x.gov ap ex co rev rt bd) :
    InstitutionalViability (adopt x rb am t ap ex co rev rt bd) := by
  obtain ⟨hev, hauth, -, -, -⟩ := hx
  obtain ⟨hcov, hno, hsep, hverif, hinter, hgamma, hbudget⟩ := hauth
  exact ⟨⟨provenanceSound_renew hev.1 _, ⟨hev.2.1.trans hscope.symm, rfl, fun _ => rfl, horig,
      Nat.le_refl t, Nat.le_add_right t rb.maxAge⟩⟩,
    ⟨hcov, hno, hsep, independentVerification_renew hverif _,
      ⟨hinter.1, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, hgamma, hbudget⟩, hap,
    ⟨⟨_, rfl⟩, ham, ⟨rb, List.mem_append_left _ hin, rfl⟩⟩,
    canonical_path_eligible_verifiedA, alternativePathResilience1835_PARTIAL.1,
    ⟨2, by simp,
      (by decide : canonicalOutcomeVerifiedA [canonicalFacility] 2 = GateOutcome.approved)⟩,
    witness_1836.2.1⟩

/-- The amendment after the second rulebook: a third, with a window of three dates. -/
def thirdAmendment : AmendmentProposal :=
  { canonicalAmendment with
    oldRulebook := rulebookV2
    newRulebook := { rulebookV2 with version := ⟨3⟩, maxAge := 3 } }

/-- The older chain's case, decided under the second rulebook. -/
def secondAppeal : Appeal :=
  { canonicalAppeal with
    challenged := evaluate recognitionGateSpecV2 herdClaim erroneousEvidence [] 10 }

theorem second_appeal_answered : MeaningfulAppeal recognitionGateSpecV2 canonicalGovernance
    secondAppeal erroneousEvidence (correctEvidence erroneousEvidence 12) verifierInst 20 30 := by
  have h1 : AppealWellFormed recognitionGateSpecV2 secondAppeal :=
    ⟨rfl, by simp [secondAppeal, canonicalAppeal], by decide,
      (evaluate_trace_complete _ _ _ _ _).1, ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl⟩
  exact ⟨h1, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl⟩, rfl, (evaluate_trace_complete _ _ _ _ _).1,
    ⟨h1, canonical_valid_review.2.1, ⟨⟨1⟩, verifierInst, 40⟩, rfl, rfl⟩,
    ⟨AppealOutcome.reversed, Or.inl rfl⟩, canonicalAppeal_timely⟩

/-- **Witness (PROVED).** The older chain's institution adopts its second rulebook at date
30 and is in order. Its rules have changed. -/
theorem new_rules_witness :
    InstitutionalViability (adopt canonicalInstitutionalState rulebookV2 thirdAmendment 30
      secondAppeal erroneousEvidence (correctEvidence erroneousEvidence 12) verifierInst 20 30) ∧
    (rulebookV2.maxAge, rulebookV1.maxAge) = (2, 10) :=
  ⟨new_rules_inside canonical_institutional_viability (by decide) rfl (by decide)
    ⟨by decide, by decide, by decide, canonical_institutional_viability.2.2.2.1.2.1.2.2.2.1,
      by decide, by decide, rfl, by decide, rfl⟩ second_appeal_answered, rfl⟩

/-- **NEGATIVE: an open case (PROVED).** The case was decided under the rules of `x`. In any
state whose rules have another version, with that same case still the open one, the
institution is out of order. -/
theorem open_case_NEGATIVE {x y : InstitutionalState} (hx : InstitutionalViability x)
    (ha : y.appeal = x.appeal) (hr : y.spec.rulebook.version ≠ x.spec.rulebook.version) :
    ¬ InstitutionalViability y := by
  intro hy
  have h1 := hx.2.2.1.1.2.2.2.1.2.2.2.1
  have h2 := hy.2.2.1.1.2.2.2.1.2.2.2.1
  rw [ha] at h2
  exact hr (h2.symm.trans h1)

/-! ## People in the state -/

section People

variable {x : ℕ → InstitutionalState} {F G : ℝ → ℝ} {θ k0 : ℝ}

open Classical in
/-- A person's capital: with financing open and capital at the threshold the facility is
given and it grows by `G`. Otherwise by `F` alone. -/
noncomputable def person (x : ℕ → InstitutionalState) (F G : ℝ → ℝ) (θ k0 : ℝ) : ℕ → ℝ
  | 0 => k0
  | t + 1 => if FinancingOpen (x t) ∧ θ ≤ person x F G θ k0 t then G (person x F G θ k0 t)
      else F (person x F G θ k0 t)

/-- **A person stays in (PROVED)** while the institution is in order. -/
theorem person_stays_in (hG : Monotone G) (hθ : θ ≤ G θ) (h0 : θ ≤ k0) {T : ℕ}
    (hv : ∀ t < T, InstitutionalViability (x t)) : ∀ t ≤ T, θ ≤ person x F G θ k0 t := by
  intro t
  induction t with
  | zero => exact fun _ => h0
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    rw [person, ite_eq_left ⟨viable_open (hv t (by omega)), h1⟩]
    exact hθ.trans (hG h1)

/-- A person who falls below the threshold stays below when own growth does not lift a person
at the threshold. -/
theorem person_out (hF : Monotone F) (hθ : F θ < θ) {T : ℕ} (hT : person x F G θ k0 T < θ)
    (n : ℕ) : person x F G θ k0 (T + n) < θ := by
  induction n with
  | zero => exact hT
  | succ n ih =>
    rw [← add_assoc, person, ite_eq_right fun h => absurd h.2 (not_le.2 ih)]
    exact (hF ih.le).trans_lt hθ

end People

/-- One budget cut at the first date and quiet after that. The newest date comes first. -/
def oneCut : ℕ → List Bool
  | 0 => []
  | t + 1 => (decide (t = 0)) :: oneCut t

/-- `true` is a budget cut. -/
def cut : Bool → Disturbance
  | true => Disturbance.budgetCut
  | false => Disturbance.none

/-- The institution with the tight levy after that history. -/
def cutPath (t : ℕ) : InstitutionalState :=
  stateAt cut canonicalInstitutionalState (tightRule canonicalInstitutionalState) (oneCut t)

theorem cutPath_open : ¬ FinancingOpen (cutPath 1) ∧
    ∀ t, InstitutionalViability (cutPath (t + 2)) := by
  have hx0 := canonical_institutional_viability
  have hs := tight_stock (e := cut) hx0 (by decide) (by intro s; cases s <;> decide)
  have hq : ∀ h : List Bool, FinancingOpen (stateAt cut canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) h) → Covered cut canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) h false := fun h ho => by
    have h1 := (hs h).2.1 ho
    have h2 := (raise_levy (e := cut) hx0 (adminCost canonicalInstitutionalState)
      (2 * adminCost canonicalInstitutionalState) h).1 ho
    unfold Covered repairCost
    show 2 * adminCost (stateAt cut _ _ h) - (stateAt cut _ _ h).budget ≤ _
    rw [h1, (hs h).1]
    exact le_trans (by omega) h2.ge
  have hr : ∀ h : List Bool, ¬ FinancingOpen (stateAt cut canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) h) → Covered cut canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) h false := fun h hc => by
    have h1 := ((hs h).2.2.2 false).2 hc
    have h2 := (raise_levy (e := cut) hx0 (adminCost canonicalInstitutionalState)
      (2 * adminCost canonicalInstitutionalState) h).2 hc
    exact h1.trans h2.ge
  refine ⟨fun h => ?_, fun t => ?_⟩
  · have h1 := (viable_cons_iff (e := cut) (f := tightRule canonicalInstitutionalState) hx0 []
      true).2.1 h
    have h2 := (raise_levy (e := cut) hx0 (adminCost canonicalInstitutionalState)
      (2 * adminCost canonicalInstitutionalState) []).1 (viable_open hx0)
    exact absurd (h1.trans h2.le) (by decide)
  · refine (viable_cons_iff (e := cut) (f := tightRule canonicalInstitutionalState) hx0
      (oneCut (t + 1)) false).1.2 ?_
    by_cases h : FinancingOpen (stateAt cut canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) (oneCut (t + 1)))
    exacts [hq _ h, hr _ h]

/-- **NEGATIVE: one closure (PROVED).** Production with output `√k`, a fifth put back and a
tenth worn out. The threshold is 5. While financing is open a person at 5 stays there for
good. One budget cut closes financing at one date. The institution is in order from the
next date on, for good, and the person is out for good. -/
theorem one_closure_NEGATIVE :
    let F := AccessTrap.own 1 (1 / 5) (1 / 2) (1 / 10)
    let G := fun k => max 5 (F k)
    (∀ t, InstitutionalViability (cutPath (t + 2))) ∧
    (∀ x : ℕ → InstitutionalState, (∀ t, InstitutionalViability (x t)) →
      ∀ t, 5 ≤ person x F G 5 5 t) ∧
    ∀ t, person cutPath F G 5 5 (t + 2) < 5 := by
  intro F G
  have hF5 : F 5 < 5 := by
    have := AccessTrap.no_facility_NEGATIVE
    simpa [AccessTrap.path, F] using this
  have h1 : person cutPath F G 5 5 1 = 5 := by
    rw [person, ite_eq_left ⟨viable_open canonical_institutional_viability, le_rfl⟩]
    exact max_eq_left hF5.le
  refine ⟨cutPath_open.2, fun x hx t => ?_, fun t => ?_⟩
  · cases t with
    | zero => exact le_rfl
    | succ t =>
      have key : ∀ t, 5 ≤ person x F G 5 5 t := by
        intro t
        induction t with
        | zero => exact le_rfl
        | succ t ih =>
          rw [person, ite_eq_left ⟨viable_open (hx t), ih⟩]
          exact le_max_left _ _
      exact key _
  · have h2 : person cutPath F G 5 5 2 = F 5 := by
      rw [person, ite_eq_right fun h => cutPath_open.1 h.1, h1]
    have key : ∀ t, 0 ≤ person cutPath F G 5 5 (t + 2) ∧ person cutPath F G 5 5 (t + 2) < 5 := by
      intro t
      induction t with
      | zero =>
        rw [zero_add, h2]
        refine ⟨?_, hF5⟩
        show 0 ≤ AccessTrap.own _ _ _ _ _
        unfold AccessTrap.own; positivity
      | succ t ih =>
        rw [show t + 1 + 2 = (t + 2) + 1 by omega, person,
          ite_eq_right fun h => absurd h.2 (not_le.2 ih.2)]
        constructor
        · show 0 ≤ AccessTrap.own _ _ _ _ _
          unfold AccessTrap.own
          have := Real.rpow_nonneg ih.1 (1 / 2 : ℝ)
          nlinarith [ih.1]
        · exact (AccessTrap.own_mono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            ih.1 ih.2.le).trans_lt hF5
    exact (key t).2

end InstitutionStaysIn

#print axioms InstitutionStaysIn.households_pay
#print axioms InstitutionStaysIn.checkers_paid
#print axioms InstitutionStaysIn.any_shock
#print axioms InstitutionStaysIn.any_path
#print axioms InstitutionStaysIn.charter_NEGATIVE
#print axioms InstitutionStaysIn.one_office
#print axioms InstitutionStaysIn.new_rules_inside
#print axioms InstitutionStaysIn.new_rules_witness
#print axioms InstitutionStaysIn.open_case_NEGATIVE
#print axioms InstitutionStaysIn.person_stays_in
#print axioms InstitutionStaysIn.person_out
#print axioms InstitutionStaysIn.one_closure_NEGATIVE
