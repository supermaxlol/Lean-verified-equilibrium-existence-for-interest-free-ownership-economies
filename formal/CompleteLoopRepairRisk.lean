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

/-! ## Chances -/

section Law

variable {S : Type*} [Fintype S] (P : List S → S → ℝ)

/-- Histories the law `P` can produce. -/
def Reach : List S → Prop
  | [] => True
  | s :: h => 0 < P h s ∧ Reach h

omit [Fintype S] in
theorem reach_tail {s : S} {h : List S} (hr : Reach P (s :: h)) : Reach P h := hr.2

variable {P} (hP0 : ∀ h s, 0 ≤ P h s)
include hP0

/-- The backward recursion keeps order. -/
theorem evalHist_mono {F G : List S → ℝ} (hFG : ∀ h, F h ≤ G h) :
    ∀ n h, evalHist P F n h ≤ evalHist P G n h
  | 0, h => hFG h
  | n + 1, h => sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (evalHist_mono hFG n (s :: h)) (hP0 h s)

/-- A positive value on a reachable history gives a positive expectation. -/
theorem evalHist_pos : ∀ (h : List S) {F : List S → ℝ}, (∀ h, 0 ≤ F h) → Reach P h → 0 < F h →
    0 < evalHist P F h.length []
  | [], _, _, _, hF => hF
  | s :: h, F, hF0, hr, hF => by
      show 0 < evalHist P F (h.length + 1) []
      rw [← evalHist_step]
      refine evalHist_pos h (fun h' => sum_nonneg fun a _ => mul_nonneg (hP0 _ _) (hF0 _)) hr.2 ?_
      exact lt_of_lt_of_le (mul_pos hr.1 hF)
        (single_le_sum (f := fun a => P h a * F (a :: h))
          (fun a _ => mul_nonneg (hP0 _ _) (hF0 _)) (mem_univ s))

/-- A function that vanishes on reachable histories has zero expectation. -/
theorem evalHist_zero : ∀ (n : ℕ) {F : List S → ℝ},
    (∀ h, Reach P h → h.length = n → F h = 0) → evalHist P F n [] = 0
  | 0, _, hF => hF [] trivial rfl
  | n + 1, F, hF => by
      rw [← evalHist_step]
      refine evalHist_zero n fun h hr hn => sum_eq_zero fun a _ => ?_
      rcases (hP0 h a).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul]
      · rw [hF (a :: h) ⟨h0, hr⟩ (by simp [hn]), mul_zero]

end Law

section Survival

variable {S : Type*} [Fintype S] (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)
  (P : List S → S → ℝ)

/-- The chance that the next repair fails, as Stage 1192's insolvent mass of
the levy less the realised cost. -/
noncomputable def failChance (h : List S) : ℝ :=
  StochasticComputeSolvency.insolventMass (P h)
    (fun s => (f h (stateAt e x0 f h) : ℝ) - (repairCost (stateAt e x0 f h) (e s) : ℝ))

/-- The expected realised cost at a history. -/
noncomputable def meanCost (h : List S) : ℝ :=
  ∑ s, P h s * (repairCost (stateAt e x0 f h) (e s) : ℝ)

/-- The largest cost with positive chance at a history. -/
noncomputable def worstCost (h : List S) : ℕ :=
  open Classical in (univ.filter fun s => 0 < P h s).sup fun s => repairCost (stateAt e x0 f h) (e s)

/-- **The chance of survival** over the next `n` dates from a history. -/
noncomputable def surv : ℕ → List S → ℝ
  | 0, _ => 1
  | n + 1, h => ∑ s, if Covered e x0 f h s then P h s * surv n (s :: h) else 0

variable {e x0 f P}

theorem failChance_eq (h : List S) :
    failChance e x0 f P h = ∑ s, if Covered e x0 f h s then 0 else P h s := by
  unfold failChance StochasticComputeSolvency.insolventMass
  refine sum_congr rfl fun s _ => ?_
  by_cases hc : Covered e x0 f h s
  · have : (repairCost (stateAt e x0 f h) (e s) : ℝ) ≤ f h (stateAt e x0 f h) := by exact_mod_cast hc
    rw [if_pos hc, if_neg (by linarith)]
  · have : (f h (stateAt e x0 f h) : ℝ) < repairCost (stateAt e x0 f h) (e s) := by
      exact_mod_cast not_le.mp hc
    rw [if_neg hc, if_pos (by linarith)]

theorem covered_mass (hP1 : ∀ h, ∑ s, P h s = 1) (h : List S) :
    ∑ s, (if Covered e x0 f h s then P h s else 0) = 1 - failChance e x0 f P h := by
  rw [failChance_eq, eq_sub_iff_add_eq, ← sum_add_distrib, ← hP1 h]
  exact sum_congr rfl fun s _ => by split_ifs <;> simp

/-- The survival recursion is OWRV's backward recursion on unbroken histories. -/
theorem evalHist_unbroken : ∀ n h,
    evalHist P (fun h => if Unbroken e x0 f h then 1 else 0) n h
      = if Unbroken e x0 f h then surv e x0 f P n h else 0
  | 0, _ => rfl
  | n + 1, h => by
      simp only [evalHist, surv, evalHist_unbroken n]
      by_cases hU : Unbroken e x0 f h
      · rw [if_pos hU]
        refine sum_congr rfl fun s _ => ?_
        by_cases hc : Covered e x0 f h s
        · rw [if_pos hc, if_pos ⟨hc, hU⟩]
        · rw [if_neg hc, if_neg fun hh => hc hh.1, mul_zero]
      · rw [if_neg hU]
        exact sum_eq_zero fun s _ => by rw [if_neg fun hh => hU hh.2, mul_zero]

variable (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1)

include hP0 in
theorem surv_nonneg : ∀ n h, 0 ≤ surv e x0 f P n h
  | 0, _ => zero_le_one
  | n + 1, h => sum_nonneg fun s _ => by
      split_ifs; exacts [mul_nonneg (hP0 h s) (surv_nonneg n _), le_rfl]

include hP0 hP1 in
/-- **Upper bound.** If at every reachable unbroken history the next repair
fails with chance at least `p`, survival is at most `(1 - p)^n`. -/
theorem surv_le {p : ℝ} (hp : p ≤ 1)
    (hf : ∀ h, Reach P h → Unbroken e x0 f h → p ≤ failChance e x0 f P h) :
    ∀ n h, Reach P h → Unbroken e x0 f h → surv e x0 f P n h ≤ (1 - p) ^ n
  | 0, _, _, _ => le_rfl
  | n + 1, h, hr, hU => by
      have hq : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
      calc surv e x0 f P (n + 1) h
          ≤ ∑ s, (if Covered e x0 f h s then P h s else 0) * (1 - p) ^ n := by
            refine sum_le_sum fun s _ => ?_
            split_ifs with hc
            · rcases (hP0 h s).eq_or_lt with h0 | h0
              · rw [← h0, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (surv_le hp hf n _ ⟨h0, hr⟩ ⟨hc, hU⟩) h0.le
            · rw [zero_mul]
        _ = (1 - failChance e x0 f P h) * (1 - p) ^ n := by rw [← sum_mul, covered_mass hP1]
        _ ≤ (1 - p) * (1 - p) ^ n := mul_le_mul_of_nonneg_right (by linarith [hf h hr hU]) hq
        _ = _ := by ring

include hP0 hP1 in
/-- **Lower bound.** If the chance of failure is at most `p`, survival is at
least `(1 - p)^n`. -/
theorem surv_ge {p : ℝ} (hp : p ≤ 1)
    (hf : ∀ h, Reach P h → Unbroken e x0 f h → failChance e x0 f P h ≤ p) :
    ∀ n h, Reach P h → Unbroken e x0 f h → (1 - p) ^ n ≤ surv e x0 f P n h
  | 0, _, _, _ => le_rfl
  | n + 1, h, hr, hU => by
      have hq : 0 ≤ (1 - p) ^ n := pow_nonneg (by linarith) n
      calc (1 - p) ^ (n + 1) = (1 - p) * (1 - p) ^ n := by ring
        _ ≤ (1 - failChance e x0 f P h) * (1 - p) ^ n :=
            mul_le_mul_of_nonneg_right (by linarith [hf h hr hU]) hq
        _ = ∑ s, (if Covered e x0 f h s then P h s else 0) * (1 - p) ^ n := by
            rw [← sum_mul, covered_mass hP1]
        _ ≤ _ := by
            refine sum_le_sum fun s _ => ?_
            split_ifs with hc
            · rcases (hP0 h s).eq_or_lt with h0 | h0
              · rw [← h0, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (surv_ge hp hf n _ ⟨h0, hr⟩ ⟨hc, hU⟩) h0.le
            · rw [zero_mul]

include hP0 hP1 in
theorem surv_le_one (n : ℕ) (h : List S) : surv e x0 f P n h ≤ 1 := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    calc surv e x0 f P (n + 1) h ≤ ∑ s, P h s := sum_le_sum fun s _ => by
          split_ifs
          exacts [mul_le_of_le_one_right (hP0 h s) (ih _), hP0 h s]
      _ = 1 := hP1 h

include hP0 hP1 in
theorem surv_antitone (h : List S) : Antitone fun n => surv e x0 f P n h := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n generalizing h with
  | zero => exact surv_le_one hP0 hP1 1 h
  | succ n ih =>
    refine sum_le_sum fun s _ => ?_
    split_ifs
    exacts [mul_le_mul_of_nonneg_left (ih _) (hP0 h s), le_rfl]

include hP0 hP1 in
/-- The chance of a failure by date `n`, as an expectation. -/
theorem one_sub_surv (n : ℕ) :
    evalHist P (fun h => if Unbroken e x0 f h then 0 else 1) n [] = 1 - surv e x0 f P n [] := by
  have h1 : ∀ n h, evalHist P (fun h => if Unbroken e x0 f h then 0 else 1) n h
      + evalHist P (fun h => if Unbroken e x0 f h then 1 else 0) n h = 1 := by
    intro n
    induction n with
    | zero => intro h; simp only [evalHist]; split_ifs <;> norm_num
    | succ n ih =>
      intro h
      simp only [evalHist]
      rw [← sum_add_distrib, ← hP1 h]
      exact sum_congr rfl fun s _ => by rw [← mul_add, ih, mul_one]
  have := h1 n []
  rw [evalHist_unbroken, if_pos (show Unbroken e x0 f [] from trivial)] at this
  linarith

theorem worst_le_iff (h : List S) :
    worstCost e x0 f P h ≤ f h (stateAt e x0 f h) ↔ ∀ s, 0 < P h s → Covered e x0 f h s := by
  classical
  unfold worstCost Covered
  rw [Finset.sup_le_iff]
  simp

include hP0 hP1 in
/-- **Certain survival to date `n` (PROVED)**, exactly when at every
reachable earlier history the levy covers the largest cost with positive
chance. -/
theorem surv_eq_one_iff (n : ℕ) :
    surv e x0 f P n [] = 1 ↔
      ∀ h, Reach P h → h.length < n → worstCost e x0 f P h ≤ f h (stateAt e x0 f h) := by
  constructor
  · intro h1 h hr hn
    rw [worst_le_iff]
    intro s hs
    by_contra hc
    have hpos := evalHist_pos hP0 (s :: h)
      (F := fun h => if Unbroken e x0 f h then 0 else 1)
      (fun h => by split_ifs <;> norm_num) ⟨hs, hr⟩ (by rw [if_neg fun hh => hc hh.1]; norm_num)
    rw [one_sub_surv hP0 hP1] at hpos
    have hle : surv e x0 f P n [] ≤ surv e x0 f P (s :: h).length [] :=
      surv_antitone hP0 hP1 [] (by simpa using hn)
    linarith
  · intro hcov
    have hU : ∀ h, Reach P h → h.length ≤ n → Unbroken e x0 f h := by
      intro h
      induction h with
      | nil => exact fun _ _ => trivial
      | cons s h ih =>
        intro hr hn
        have hn' : h.length < n := by simpa using hn
        exact ⟨(worst_le_iff h).1 (hcov h hr.2 hn') s hr.1, ih hr.2 hn'.le⟩
    have := evalHist_zero hP0 n (F := fun h => if Unbroken e x0 f h then 0 else 1)
      fun h hr hn => if_pos (hU h hr hn.le)
    rw [one_sub_surv hP0 hP1] at this
    linarith

/-! ### On OWRV's trajectory measure -/

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem measurableSet_prefix (n : ℕ) (Q : List S → Prop) :
    MeasurableSet {ω : ℕ → S | Q (prefixList n ω)} := by
  classical
  have : {ω : ℕ → S | Q (prefixList n ω)}
      = (fun ω => if Q (prefixList n ω) then (1 : ℝ) else 0) ⁻¹' {1} := by ext ω; simp
  rw [this]
  exact measurable_prefixList_comp n (fun h => if Q h then (1 : ℝ) else 0)
    (measurableSet_singleton 1)

/-- **The law of the state (PROVED).** The chance that the institution's
state at date `n` has a property is the backward recursion of its indicator. -/
theorem state_law (Q : InstitutionalState → Prop) [DecidablePred Q] (n : ℕ) :
    (trajLaw P hP0 hP1 {ω | Q (stateAt e x0 f (prefixList n ω))}).toReal
      = evalHist P (fun h => if Q (stateAt e x0 f h) then 1 else 0) n [] :=
  trajLaw_prefix_set hP0 hP1 n fun h => Q (stateAt e x0 f h)

/-- **The chance that financing is open at the next date (PROVED)**, earlier
failures included: the expected chance that the levy covers the cost. -/
theorem open_chance (hx0 : InstitutionalViability x0) (n : ℕ) :
    (trajLaw P hP0 hP1 {ω | FinancingOpen (stateAt e x0 f (prefixList (n + 1) ω))}).toReal
      = evalHist P (fun h => 1 - failChance e x0 f P h) n [] := by
  classical
  rw [state_law hP0 hP1 FinancingOpen, ← evalHist_step]
  congr 1
  funext h
  rw [← covered_mass hP1]
  refine sum_congr rfl fun s _ => ?_
  by_cases hc : Covered e x0 f h s
  · rw [if_pos ((viable_cons_iff hx0 h s).2.2 hc), if_pos hc, mul_one]
  · rw [if_neg fun ho => hc ((viable_cons_iff hx0 h s).2.1 ho), if_neg hc, mul_zero]

/-- **The chance of survival to date `n` (PROVED).** -/
theorem survival_chance (hx0 : InstitutionalViability x0) (n : ℕ) :
    (trajLaw P hP0 hP1 {ω | ∀ t ≤ n,
      InstitutionalViability (stateAt e x0 f (prefixList t ω))}).toReal = surv e x0 f P n [] := by
  simp only [← unbroken_iff hx0]
  rw [trajLaw_prefix_set hP0 hP1 n (Unbroken e x0 f), evalHist_unbroken,
    if_pos (show Unbroken e x0 f [] from trivial)]

/-- **Survival forever is the limit of survival to each date (PROVED).** -/
theorem survival_forever (hx0 : InstitutionalViability x0) :
    Filter.Tendsto (fun n => surv e x0 f P n []) Filter.atTop
      (nhds (trajLaw P hP0 hP1 {ω | ∀ t,
        InstitutionalViability (stateAt e x0 f (prefixList t ω))}).toReal) := by
  have := isProbabilityMeasure_trajLaw hP0 hP1
  have hset : {ω : ℕ → S | ∀ t, InstitutionalViability (stateAt e x0 f (prefixList t ω))}
      = ⋂ n, {ω | ∀ t ≤ n, InstitutionalViability (stateAt e x0 f (prefixList t ω))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h _ t _ => h t, fun h t => h t t le_rfl⟩
  have hm : ∀ n, MeasurableSet {ω : ℕ → S | ∀ t ≤ n,
      InstitutionalViability (stateAt e x0 f (prefixList t ω))} := fun n => by
    simp only [← unbroken_iff hx0]
    exact measurableSet_prefix n _
  have hlim := tendsto_measure_iInter_atTop (μ := trajLaw P hP0 hP1)
    (fun n => (hm n).nullMeasurableSet)
    (fun n k hnk ω hω t ht => hω t (ht.trans hnk)) ⟨0, measure_ne_top _ _⟩
  rw [hset]
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim).congr fun n => ?_
  exact survival_chance hP0 hP1 hx0 n

/-- **Certain survival (PROVED).** The institution stays viable forever with
probability one exactly when, at every reachable history, the levy covers
the largest cost with positive chance. -/
theorem certain_iff (hx0 : InstitutionalViability x0) :
    trajLaw P hP0 hP1 {ω | ∀ t, InstitutionalViability (stateAt e x0 f (prefixList t ω))} = 1 ↔
      ∀ h, Reach P h → worstCost e x0 f P h ≤ f h (stateAt e x0 f h) := by
  have := isProbabilityMeasure_trajLaw hP0 hP1
  have hlim := survival_forever (e := e) (f := f) hP0 hP1 hx0
  constructor
  · intro h1 h hr
    rw [h1, ENNReal.toReal_one] at hlim
    have hge : ∀ n, 1 ≤ surv e x0 f P n [] := fun n =>
      (surv_antitone hP0 hP1 []).le_of_tendsto hlim n
    exact (surv_eq_one_iff hP0 hP1 (h.length + 1)).1
      (le_antisymm (surv_le_one hP0 hP1 _ _) (hge _)) h hr (Nat.lt_succ_self _)
  · intro hcov
    have h1 : ∀ n, surv e x0 f P n [] = 1 := fun n =>
      (surv_eq_one_iff hP0 hP1 n).2 fun h hr _ => hcov h hr
    simp only [h1] at hlim
    have := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top, this,
      ENNReal.toReal_one]

/-- **Certain failure in the long run (PROVED).** If the chance of a failed
repair stays at least `p > 0` while the institution is unbroken, it fails at
some date with probability one. -/
theorem fails_eventually (hx0 : InstitutionalViability x0) {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1)
    (hf : ∀ h, Reach P h → Unbroken e x0 f h → p ≤ failChance e x0 f P h) :
    trajLaw P hP0 hP1 {ω | ∀ t, InstitutionalViability (stateAt e x0 f (prefixList t ω))} = 0 := by
  have := isProbabilityMeasure_trajLaw hP0 hP1
  have hlim := survival_forever (e := e) (f := f) hP0 hP1 hx0
  have h0 : Filter.Tendsto (fun n => surv e x0 f P n []) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => surv_nonneg hP0 n []) (fun n => surv_le hP0 hP1 hp hf n [] trivial trivial)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))
  exact ((ENNReal.toReal_eq_zero_iff _).mp (tendsto_nhds_unique hlim h0)).resolve_right
    (measure_ne_top _ _)

end Survival

/-! ## What the levy buys -/

section Levy

variable {S : Type*} {e : S → Disturbance} {x0 : InstitutionalState}

/-- Costs move only with the disturbance. -/
theorem adminCost_disturbed (x : InstitutionalState) (d : Disturbance) :
    adminCost (disturbedState x d) = if d = Disturbance.costSurge then 2 * adminCost x
      else adminCost x := by
  cases d <;> simp [disturbedState, adminCost] <;> ring

theorem adminCost_riskStep (x0 x : InstitutionalState) (f : ℕ) (d : Disturbance) :
    adminCost (riskStep x0 x f d) = adminCost (disturbedState x d) := by
  unfold riskStep; split_ifs <;> rfl

/-- The levy is spent on administration whether or not the repair works. -/
theorem budget_riskStep (x0 x : InstitutionalState) (f : ℕ) (d : Disturbance) :
    (riskStep x0 x f d).budget
      = (disturbedState x d).budget + f - adminCost (disturbedState x d) := by
  unfold riskStep; split_ifs <;> rfl

/-- Administrative cost never falls along a history. -/
theorem adminCost_ge (f : LevyRule S) (h : List S) :
    adminCost x0 ≤ adminCost (stateAt e x0 f h) := by
  induction h with
  | nil => exact le_rfl
  | cons s h ih =>
    refine ih.trans ?_
    show _ ≤ adminCost (riskStep _ _ _ _)
    rw [adminCost_riskStep, adminCost_disturbed]
    split_ifs <;> omega

/-- **A higher levy plan never adds a failure (PROVED).** For plans set by
history, raising the levy keeps every unbroken history unbroken. -/
theorem unbroken_mono {g g' : List S → ℕ} (hg : ∀ h, g h ≤ g' h) (h : List S)
    (hU : Unbroken e x0 (fun h _ => g h) h) : Unbroken e x0 (fun h _ => g' h) h := by
  have key : ∀ h, adminCost (stateAt e x0 (fun h _ => g h) h)
        = adminCost (stateAt e x0 (fun h _ => g' h) h) ∧
      (stateAt e x0 (fun h _ => g h) h).budget ≤ (stateAt e x0 (fun h _ => g' h) h).budget := by
    intro h
    induction h with
    | nil => exact ⟨rfl, le_rfl⟩
    | cons s h ih =>
      obtain ⟨h1, h2⟩ := ih
      simp only [stateAt]
      rw [adminCost_riskStep, adminCost_riskStep, budget_riskStep, budget_riskStep,
        adminCost_disturbed, adminCost_disturbed, h1]
      refine ⟨rfl, ?_⟩
      have := hg h
      cases e s <;> simp only [disturbedState, reduceCtorEq, if_false, if_true] <;> omega
  induction h with
  | nil => trivial
  | cons s h ih =>
    refine ⟨?_, ih hU.2⟩
    have hc := hU.1
    obtain ⟨h1, h2⟩ := key h
    have := hg h
    unfold Covered repairCost at hc ⊢
    rw [adminCost_disturbed] at hc ⊢
    rw [h1] at hc
    revert hc
    cases e s <;> simp only [disturbedState, reduceCtorEq, if_false, if_true] <;> omega

theorem surv_mono_levy [Fintype S] {P : List S → S → ℝ} (hP0 : ∀ h s, 0 ≤ P h s)
    {g g' : List S → ℕ} (hg : ∀ h, g h ≤ g' h) (n : ℕ) :
    surv e x0 (fun h _ => g h) P n [] ≤ surv e x0 (fun h _ => g' h) P n [] := by
  have h1 := evalHist_unbroken (e := e) (x0 := x0) (f := fun h _ => g h) (P := P) n []
  have h2 := evalHist_unbroken (e := e) (x0 := x0) (f := fun h _ => g' h) (P := P) n []
  rw [if_pos (show Unbroken e x0 _ [] from trivial)] at h1 h2
  rw [← h1, ← h2]
  refine evalHist_mono hP0 (fun h => ?_) n []
  by_cases hU : Unbroken e x0 (fun h _ => g h) h
  · rw [if_pos hU, if_pos (unbroken_mono hg h hU)]
  · rw [if_neg hU]; split_ifs <;> norm_num

/-! ### The always repaired model as a special case -/

/-- The Stage 1862 levy: four times current cost. -/
def maintenanceRule : LevyRule S := fun _ x => 4 * adminCost x

theorem cost_le_maintenance (x : InstitutionalState) (d : Disturbance) :
    repairCost x d ≤ 4 * adminCost x := by
  unfold repairCost
  rw [adminCost_disturbed]
  split_ifs <;> omega

theorem gov_instPath (d : ℕ → Disturbance) (t : ℕ) : (instPath x0 d t).gov = x0.gov := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← ih]; rfl

/-- **The existing model is the case where the levy always covers the cost
(PROVED).** Under the Stage 1862 levy no repair ever fails, and the state on
every history is exactly the state of `instPath`. -/
theorem maintenance_eq_instPath (ω : ℕ → S) (t : ℕ) :
    Unbroken e x0 maintenanceRule (prefixList t ω) ∧
      stateAt e x0 maintenanceRule (prefixList t ω) = instPath x0 (fun k => e (ω k)) t := by
  induction t with
  | zero => exact ⟨trivial, rfl⟩
  | succ t ih =>
    obtain ⟨hU, hs⟩ := ih
    refine ⟨⟨cost_le_maintenance _ _, hU⟩, ?_⟩
    show riskStep x0 (stateAt e x0 maintenanceRule (prefixList t ω)) _ (e (ω t)) = _
    rw [hs]
    unfold riskStep
    rw [if_pos (cost_le_maintenance _ _)]
    show successorState _ (fullRepair x0 _ (4 * adminCost _)) _
      = successorState _ (maintenanceAction _) _
    congr 1
    unfold fullRepair maintenanceAction
    rw [gov_instPath]

end Levy

end CompleteLoopRepairRisk
