/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCapitalRange
import CompleteLoopDisturbanceLaw
import CompleteLoopTree
import StochasticComputeSolvency

/-!
# Repair that can fail: the institution under real uncertainty

**Status: PROVED.**

The core's institution (`CompleteLoopOneChain`) is given its disturbance
path, and its repair always works. Here the shocks are drawn, the levy is
set before each draw, and a levy that is too small makes the repair fail.

## What is random, what is chosen, what is given

- **Random.** The shocks. `P h s` is the chance of shock `s` after history
  `h` (a list, newest shock first, as in OWRV). The set of shocks is finite,
  and `e` reads each shock as one of Stage 1862's eight disturbances. Chances
  may depend on the whole history.
- **Chosen before the draw.** The levy. A levy rule sees the history and the
  institution's state there, never the next shock.
- **Derived.** The realised cost of repair (`repairCost`): twice the
  administrative cost after the disturbance, less the budget left. It pays
  this date's administration and leaves the next date's in reserve. Whether
  the repair works, whether the institution is viable, and whether financing
  is open all follow from the cost and the levy.
- **Given.** The chances, the costs of the starting institution and how each
  disturbance changes them (Stage 1862), the levy rule until votes set it,
  and what an unfunded repair does: the money is spent, nothing is restored
  and the facility the financing gate needs is not staffed (`failedStep`).

A failure is not forever. The institution is outside its viable set and
financing is closed until a later levy covers the cost again.

## Results

- `repair_iff` (**PROVED**): from any state with the starting charter, the
  next state is viable, and financing is open, exactly when the levy covers
  the realised cost. The closure uses Stage 1834: without its facility the
  financing gate blocks every route to the market.
- `state_law`, `survival_chance`, `survival_forever`, `open_chance`
  (**PROVED**): the law of the state on OWRV's trajectory measure, the chance
  of no failure up to each date as a recursion (`surv`), survival forever as
  its limit, and the chance that financing is open at a date when earlier
  failures may have been repaired.
- `certain_iff` (**PROVED**): survival forever has probability one exactly
  when, at every reachable history, the levy covers the largest cost with
  positive chance. `surv_eq_one_iff` is the version up to a date.
- `surv_le`, `surv_ge`, `fails_eventually` (**PROVED**): a chance of failure
  of at least (at most) `p` at each date gives survival of at most (at least)
  `(1 - p)^n`. With `p > 0` the institution fails at some date for sure.
- `surv_mono_levy` (**PROVED**): a higher levy plan never lowers the chance
  of survival.
- `maintenance_eq_instPath`, `riskChain_maintenance` (**PROVED**): under the
  Stage 1862 levy no repair fails, the state is exactly `instPath`, and the
  chain here holds together with the core's `OneChainAt`. The old model is
  the special case where the levy always covers the cost.
- `cap_closed`, `cap_unbroken`, `cap_first_failure` (**PROVED**): while
  financing is closed no new claims are issued, so capital only wears out.
  Until the first failure capital follows the equilibrium path. The first
  failure takes it off that path.
- `reach_weights`, `histProb_traj`, `nodeOpen_child`, `closed_claims`
  (**PROVED**): the same objects on the households' tree of shock histories
  (`CompleteLoopTree.Hist`). Node chances add up over the next shock and are
  OWRV probabilities. A node is open exactly when the levy set at its parent
  covers the cost of its last shock. At a closed node a household carries out
  at most the undepreciated part of the claims it brought in. Both plug into
  `TreeEcon`: the chances as `ProbWeights`, the closure as its switch `κ`.
  The nodes are the histories the law can produce (`reachTree`), so the
  possible shocks may change with the history.
- `risk_chain` (**PROVED**): from conditions on technology, patience and the
  levy alone (`CompleteLoopCapitalRange.Plain`, no assumed capital range), and
  with a levy plan fixed by date, one equilibrium
  capital path serves every shock path. The economy's links hold on it at
  every date, and the whole milestone chain holds up to date `n` with exactly
  the survival chance.
- `risk_witness`, `certain_witness`, `reopen_witness`: an economy with yearly
  numbers under a history-dependent law that cuts the budget with chance
  `1/4`. A levy of 150 costs 1.5% of output and gives survival `(3/4)^n` and
  failure in the long run. A levy of 200 costs 2% and gives the whole chain
  forever with probability one. Safety costs half a percent of output. After a
  cut the levy of 150 reopens financing at the next quiet date.
- `reach_witness`: the law that cuts the budget, on the tree of its own
  histories, where the possible shocks change with the last one.
- `tree_witness`: a two-shock tree where the law gives the weights, the node
  after a cut is closed, and its limit binds.

## NEGATIVE

- `full_depreciation_NEGATIVE`: with full depreciation a closed node carries
  nothing out.
- `mean_levy_NEGATIVE`: a levy equal to the expected cost, rounded up,
  survives with chance only `(1/2)^n`.
- `recurring_cost_NEGATIVE`: if budget cuts keep a chance of at least `p > 0`,
  any levy that stays below twice the starting administrative cost fails at
  some date with probability one.

## Remaining gaps

- **Households do not see the risk in this file.** In `risk_chain` they plan
  as if financing stays open. So the path is an equilibrium only on histories
  without a failure. `CompleteLoopRepairTree` puts the institution on the
  households' event tree, where they do see it. `capOn` takes the households'
  choice as given.
- **Trade in existing claims at a closed node is left out.** The tree
  economy's limit (`closed_claims`) is on each household. The institution's
  rule blocks only new claims, so households could still sell old claims to
  each other. `closed_total` shows that the limit on each household implies
  the limit on the total.
- **The limit needs `δ < 1` to be of use.** With full depreciation a closed node
  carries nothing out, so its children have no capital and no income.
- **Debt in the witnesses.** In `witR` both households work half the time and
  one is less patient. No statement here says that claims stay nonnegative.
  A check on paper says that the less patient household ends in debt. The
  tree economy rules debt out in each household's own choice.
- **Compute's rent goes to nobody in `risk_chain`.** When compute capacity is
  short, its price is above its running cost. The single chain counts the
  whole price as goods used up, so the rent leaves the economy. Goods balance
  as written holds, but goods are lost exactly when compute is scarce.
  `CompleteLoopTreeEconomy.goods_core` closes this on the event tree by paying
  the rent to the owners.
- **A levy above administration piles up.** The institution uses only its
  administrative costs. The rest of the levy stays in its budget until a cut
  destroys it. In the witnesses the levies of 150 and 200 leave a stock that
  grows by 50 and 100 a date. `CompleteLoopRepairLedger` proves this and gives
  the levy that leaves nothing over.
- **Compute capacity is free.** It is the same at every date, costs nothing and
  never wears out. Votes on investment, paid from the rent, are to close this.
- The levy rule is given. Votes are to set it.
- In `risk_chain` the levy plan depends on the date only. A levy that reacts
  to past shocks moves net wages with them, and so needs the event tree too.
- The limits of `CompleteLoopCapitalRange` carry over: the range is proved to
  exist and not computed, and curvature one and zero depreciation are left out.
-/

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
    ⟨2, by simp,
      (by decide : canonicalOutcomeVerifiedA [canonicalFacility] 2 = GateOutcome.approved)⟩,
    witness_1836.2.1⟩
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
    rw [ite_eq_left hc, ite_eq_right (by linarith)]
  · have : (f h (stateAt e x0 f h) : ℝ) < repairCost (stateAt e x0 f h) (e s) := by
      exact_mod_cast not_le.mp hc
    rw [ite_eq_right hc, ite_eq_left (by linarith)]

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
      · rw [ite_eq_left hU]
        refine sum_congr rfl fun s _ => ?_
        by_cases hc : Covered e x0 f h s
        · rw [ite_eq_left hc, ite_eq_left ⟨hc, hU⟩]
        · rw [ite_eq_right hc, ite_eq_right fun hh => hc hh.1, mul_zero]
      · rw [ite_eq_right hU]
        exact sum_eq_zero fun s _ => by rw [ite_eq_right fun hh => hU hh.2, mul_zero]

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

include hP1 in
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
      rw [← sum_add_distrib]
      refine Eq.trans (sum_congr rfl fun s _ => ?_) (hP1 h)
      rw [← mul_add, ih, mul_one]
  have := h1 n []
  rw [evalHist_unbroken, ite_eq_left (show Unbroken e x0 f [] from trivial)] at this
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
      (fun h => by split_ifs <;> norm_num) ⟨hs, hr⟩ (by rw [ite_eq_right fun hh => hc hh.1]; norm_num)
    rw [one_sub_surv hP1] at hpos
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
      fun h hr hn => ite_eq_left (hU h hr hn.le)
    rw [one_sub_surv hP1] at this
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
      = evalHist P (fun h => if Q (stateAt e x0 f h) then 1 else 0) n [] := by
  have := Classical.decEq S
  exact trajLaw_prefix_set hP0 hP1 n fun h => Q (stateAt e x0 f h)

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
  · rw [ite_eq_left ((viable_cons_iff hx0 h s).2.2 hc), ite_eq_left hc, mul_one]
  · rw [ite_eq_right fun ho => hc ((viable_cons_iff hx0 h s).2.1 ho), ite_eq_right hc, mul_zero]

/-- **The chance of survival to date `n` (PROVED).** -/
theorem survival_chance (hx0 : InstitutionalViability x0) (n : ℕ) :
    (trajLaw P hP0 hP1 {ω | ∀ t ≤ n,
      InstitutionalViability (stateAt e x0 f (prefixList t ω))}).toReal = surv e x0 f P n [] := by
  have := Classical.decEq S
  simp only [← unbroken_iff hx0]
  rw [trajLaw_prefix_set hP0 hP1 n (Unbroken e x0 f), evalHist_unbroken,
    ite_eq_left (show Unbroken e x0 f [] from trivial)]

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
  cases d <;> simp [disturbedState, adminCost]; ring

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
      cases e s <;> simp only [disturbedState, reduceCtorEq, ite_false, ite_true] <;> omega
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
    cases e s <;> simp only [disturbedState, reduceCtorEq, ite_false, ite_true] <;> omega

theorem surv_mono_levy [Fintype S] {P : List S → S → ℝ} (hP0 : ∀ h s, 0 ≤ P h s)
    {g g' : List S → ℕ} (hg : ∀ h, g h ≤ g' h) (n : ℕ) :
    surv e x0 (fun h _ => g h) P n [] ≤ surv e x0 (fun h _ => g' h) P n [] := by
  have h1 := evalHist_unbroken (e := e) (x0 := x0) (f := fun h _ => g h) (P := P) n []
  have h2 := evalHist_unbroken (e := e) (x0 := x0) (f := fun h _ => g' h) (P := P) n []
  rw [ite_eq_left (show Unbroken e x0 _ [] from trivial)] at h1 h2
  rw [← h1, ← h2]
  refine evalHist_mono hP0 (fun h => ?_) n []
  by_cases hU : Unbroken e x0 (fun h _ => g h) h
  · rw [ite_eq_left hU, ite_eq_left (unbroken_mono hg h hU)]
  · rw [ite_eq_right hU]; split_ifs <;> norm_num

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
    rw [ite_eq_left (show _ ≤ maintenanceRule (prefixList t ω) _ from cost_le_maintenance _ _)]
    show successorState _ (fullRepair x0 _ (4 * adminCost _)) _
      = successorState _ (maintenanceAction _) _
    congr 1
    unfold fullRepair maintenanceAction
    rw [gov_instPath]

end Levy

/-! ## New claims while financing is closed -/

section Capital

variable {S : Type*} (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)

open Classical in
/-- Capital on histories. While financing is open the next capital is what
the plan `pol` chooses. While it is closed no new claims are issued, so it
is at most the undepreciated capital. -/
noncomputable def capOn (δ K0 : ℝ) (pol : List S → ℝ → ℝ) : List S → ℝ
  | [] => K0
  | _ :: h => if FinancingOpen (stateAt e x0 f h) then pol h (capOn δ K0 pol h)
      else min (pol h (capOn δ K0 pol h)) ((1 - δ) * capOn δ K0 pol h)

variable {e x0 f}

open Classical in
/-- **Capital only wears out while financing is closed (PROVED).** -/
theorem cap_closed {δ : ℝ} (hδ : δ ≤ 1) (K0 : ℝ) (pol : List S → ℝ → ℝ) (ω : ℕ → S) (t : ℕ) :
    ∀ n, (∀ k < n, ¬ FinancingOpen (stateAt e x0 f (prefixList (t + k) ω))) →
      capOn e x0 f δ K0 pol (prefixList (t + n) ω)
        ≤ (1 - δ) ^ n * capOn e x0 f δ K0 pol (prefixList t ω)
  | 0, _ => by simp
  | n + 1, hcl => by
      have ih := cap_closed hδ K0 pol ω t n fun k hk => hcl k (Nat.lt_succ_of_lt hk)
      show (if FinancingOpen (stateAt e x0 f (prefixList (t + n) ω)) then _ else min _ _) ≤ _
      rw [ite_eq_right (hcl n (Nat.lt_succ_self n))]
      refine (min_le_right _ _).trans ?_
      rw [pow_succ']
      calc (1 - δ) * capOn e x0 f δ K0 pol (prefixList (t + n) ω)
          ≤ (1 - δ) * ((1 - δ) ^ n * capOn e x0 f δ K0 pol (prefixList t ω)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = _ := by ring

theorem unbroken_open (hx0 : InstitutionalViability x0) :
    ∀ h : List S, Unbroken e x0 f h → FinancingOpen (stateAt e x0 f h)
  | [], _ => viable_open hx0
  | s :: h, hU => (viable_cons_iff hx0 h s).2.2 hU.1

open Classical in
/-- With the plan of a path `L`, capital follows `L` on every unbroken
history. -/
theorem cap_unbroken (hx0 : InstitutionalViability x0) (δ : ℝ) (L : ℕ → ℝ) :
    ∀ h : List S, Unbroken e x0 f h →
      capOn e x0 f δ (L 0) (fun h _ => L (h.length + 1)) h = L h.length
  | [], _ => rfl
  | s :: h, hU => by
      show (if FinancingOpen (stateAt e x0 f h) then _ else _) = _
      rw [ite_eq_left (unbroken_open hx0 h hU.2)]
      rfl

open Classical in
/-- **The first failure takes capital off the path (PROVED).** After it the
next capital is at most the undepreciated part of `L`, whatever shock comes
next. So wherever `L` needs new claims, capital falls below it. -/
theorem cap_first_failure (hx0 : InstitutionalViability x0) (δ : ℝ) (L : ℕ → ℝ) {h : List S}
    (hU : Unbroken e x0 f h) {s : S} (hs : ¬ Covered e x0 f h s) (a : S) :
    capOn e x0 f δ (L 0) (fun h _ => L (h.length + 1)) (a :: s :: h)
        ≤ (1 - δ) * L (h.length + 1) ∧
      ((1 - δ) * L (h.length + 1) < L (h.length + 2) →
        capOn e x0 f δ (L 0) (fun h _ => L (h.length + 1)) (a :: s :: h) < L (h.length + 2)) := by
  have hle : capOn e x0 f δ (L 0) (fun h _ => L (h.length + 1)) (a :: s :: h)
      ≤ (1 - δ) * L (h.length + 1) := by
    show (if FinancingOpen (stateAt e x0 f (s :: h)) then _ else min _
      (_ * (if FinancingOpen (stateAt e x0 f h) then _ else _))) ≤ _
    rw [ite_eq_right fun ho => hs ((viable_cons_iff hx0 h s).2.1 ho), ite_eq_left (unbroken_open hx0 h hU)]
    exact min_le_right _ _
  exact ⟨hle, fun hlt => lt_of_le_of_lt hle hlt⟩

end Capital

/-! ## On the households' event tree -/

section TreeJoin

open CompleteLoopTree

variable {S : Type*}

/-- The chance of a history: the product of its shocks' chances. -/
def histProb (P : List S → S → ℝ) : List S → ℝ
  | [] => 1
  | s :: h => P h s * histProb P h

theorem histProb_nonneg {P : List S → S → ℝ} (hP0 : ∀ h s, 0 ≤ P h s) :
    ∀ h, 0 ≤ histProb P h
  | [] => zero_le_one
  | s :: h => mul_nonneg (hP0 h s) (histProb_nonneg hP0 h)

theorem histProb_pos_iff {P : List S → S → ℝ} (hP0 : ∀ h s, 0 ≤ P h s) :
    ∀ h, 0 < histProb P h ↔ Reach P h
  | [] => iff_of_true zero_lt_one trivial
  | s :: h => by
      show 0 < P h s * histProb P h ↔ 0 < P h s ∧ Reach P h
      rw [← histProb_pos_iff hP0 h]
      exact ⟨fun hh => ⟨pos_of_mul_pos_left hh (histProb_nonneg hP0 h),
        pos_of_mul_pos_right hh (hP0 h s)⟩, fun hh => mul_pos hh.1 hh.2⟩

/-- **The chances add up over the next shock (PROVED).** -/
theorem histProb_sum [Fintype S] {P : List S → S → ℝ} (hP1 : ∀ h, ∑ s, P h s = 1) (h : List S) :
    ∑ s, histProb P (s :: h) = histProb P h := by
  show ∑ s, P h s * histProb P h = _
  rw [← sum_mul, hP1, one_mul]

theorem evalHist_smul [Fintype S] (P : List S → S → ℝ) (c : ℝ) (F : List S → ℝ) :
    ∀ n h, evalHist P (fun h => c * F h) n h = c * evalHist P F n h
  | 0, _ => rfl
  | n + 1, h => by
      simp only [evalHist, evalHist_smul P c F n, mul_sum]
      exact sum_congr rfl fun s _ => by ring

theorem evalHist_point [Fintype S] [DecidableEq S] (P : List S → S → ℝ) :
    ∀ h, evalHist P (fun h' => if h' = h then 1 else 0) h.length [] = histProb P h
  | [] => by simp [evalHist, histProb]
  | s :: h => by
      show evalHist P _ (h.length + 1) [] = P h s * histProb P h
      rw [← evalHist_step, ← evalHist_point P h, ← evalHist_smul]
      congr 1
      funext h'
      by_cases hh : h' = h
      · subst hh; simp
      · simp [hh]

/-- **The chance of a history is its probability on OWRV's measure (PROVED).** -/
theorem histProb_traj [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : List S → S → ℝ} (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1) (h : List S) :
    (trajLaw P hP0 hP1 {ω | prefixList h.length ω = h}).toReal = histProb P h := by
  classical
  rw [← evalHist_point P h]
  exact trajLaw_prefix_set hP0 hP1 h.length fun h' => h' = h

variable {T : ℕ}

/-- A node of the tree of shock histories as a list, newest shock first. -/
def nodeList (n : Hist S T) : List S := (List.ofFn n.2).reverse

/-- The child of a node after shock `s`. -/
def child (n : Hist S T) (hn : n.1.val < T) (s : S) : Hist S T :=
  ⟨⟨n.1.val + 1, by omega⟩, Fin.snoc (α := fun _ => S) n.2 s⟩

theorem nodeList_length (n : Hist S T) : (nodeList n).length = n.1.val := by
  simp [nodeList]

theorem nodeList_child (n : Hist S T) (hn : n.1.val < T) (s : S) :
    nodeList (child n hn s) = s :: nodeList n := by
  unfold nodeList child
  simp only
  rw [List.ofFn_succ_last]
  simp

theorem par_child (n : Hist S T) (hn : n.1.val < T) (s : S) :
    (histTree S T).par (child n hn s) = some n := by
  show histPar (child n hn s) = some n
  unfold histPar child
  rw [dite_eq_right (Nat.succ_ne_zero _)]
  congr 1
  obtain ⟨⟨t, ht⟩, v⟩ := n
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i
  exact Fin.snoc_castSucc (α := fun _ => S) s v i

/-- Every node with a parent is that parent's child after its last shock. -/
theorem nodeList_par {n m : Hist S T} (h : (histTree S T).par n = some m) :
    ∃ s, nodeList n = s :: nodeList m := by
  obtain ⟨⟨t, ht⟩, v⟩ := n
  cases t with
  | zero => simp [histTree, histPar] at h
  | succ t =>
    simp only [histTree, histPar, Nat.succ_ne_zero, dite_eq_right, not_false_eq_true,
      Option.some.injEq] at h
    subst h
    refine ⟨v (Fin.last t), ?_⟩
    unfold nodeList
    simp only
    rw [List.ofFn_succ_last]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append]
    rfl

theorem nodeList_injective : Function.Injective (nodeList : Hist S T → List S) := by
  rintro ⟨⟨t, ht⟩, v⟩ ⟨⟨t', ht'⟩, v'⟩ h
  have hl := congrArg List.length h
  rw [nodeList_length, nodeList_length] at hl
  obtain rfl : t = t' := hl
  have := List.ofFn_injective (List.reverse_injective h)
  subst this
  rfl

/-- **The chance of a node.** Household `j`'s weight at a node is
`β_j ^ rank n * nodeProb P n`. -/
def nodeProb (P : List S → S → ℝ) (n : Hist S T) : ℝ := histProb P (nodeList n)

/-- **Node chances add up over the next shock (PROVED)**, and the root has
chance one. -/
theorem nodeProb_sum [Fintype S] {P : List S → S → ℝ} (hP1 : ∀ h, ∑ s, P h s = 1)
    (n : Hist S T) (hn : n.1.val < T) : ∑ s, nodeProb P (child n hn s) = nodeProb P n := by
  simp only [nodeProb, nodeList_child]
  exact histProb_sum hP1 _

theorem nodeProb_root (P : List S → S → ℝ) (v : Fin 0 → S) :
    nodeProb P (⟨⟨0, Nat.succ_pos T⟩, v⟩ : Hist S T) = 1 := by
  simp [nodeProb, nodeList, histProb]

variable (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)

/-- Financing is open at a node. -/
def NodeOpen (n : Hist S T) : Prop := FinancingOpen (stateAt e x0 f (nodeList n))

/-- The levy set at a node, before the next shock. -/
def nodeLevy (n : Hist S T) : ℕ := f (nodeList n) (stateAt e x0 f (nodeList n))

open Classical in
/-- The tree economy's switch: one where financing is open, zero where a
failed repair has closed it. -/
noncomputable def nodeKappa (n : Hist S T) : ℝ := if NodeOpen e x0 f n then 1 else 0

variable {e x0 f}

/-- **On the tree (PROVED):** financing is open after shock `s` exactly when
the levy set at the parent covers the cost of `s`. -/
theorem nodeOpen_child (hx0 : InstitutionalViability x0) (n : Hist S T) (hn : n.1.val < T) (s : S) :
    NodeOpen e x0 f (child n hn s) ↔
      repairCost (stateAt e x0 f (nodeList n)) (e s) ≤ nodeLevy e x0 f n := by
  unfold NodeOpen
  rw [nodeList_child]
  exact (viable_cons_iff hx0 _ s).2

/-- The switch after shock `s` is one or zero as the levy covers its cost or
not. -/
theorem nodeKappa_child (hx0 : InstitutionalViability x0) (n : Hist S T) (hn : n.1.val < T)
    (s : S) : nodeKappa e x0 f (child n hn s)
      = if repairCost (stateAt e x0 f (nodeList n)) (e s) ≤ nodeLevy e x0 f n then 1 else 0 := by
  unfold nodeKappa
  by_cases hc : repairCost (stateAt e x0 f (nodeList n)) (e s) ≤ nodeLevy e x0 f n
  · rw [ite_eq_left ((nodeOpen_child hx0 n hn s).2 hc), ite_eq_left hc]
  · rw [ite_eq_right fun ho => hc ((nodeOpen_child hx0 n hn s).1 ho), ite_eq_right hc]

/-- On any tree, a node with switch zero lets out at most the undepreciated
part of the claims brought in. -/
theorem claims_of_closed {Nd I : Type*} {E : TreeEcon Nd I} {K : Nd → ℝ} {j : I} {a : Nd → ℝ}
    (ha : Feasible E K j a) {n : Nd} (h0 : E.κ n = 0) : a n ≤ (1 - E.dep) * ain E j a n := by
  have h := ((ha n).2).trans (min_le_left _ _)
  rw [h0] at h
  simpa using h

/-- **What a failure does to a household (PROVED).** With the switch
`nodeKappa` in the tree economy, a feasible plan carries out of a closed node
at most the undepreciated part of the claims it brought in. The registration
gate admits no new claims. The return and income at the node do not change,
since the capital is already in place. -/
theorem closed_claims {I : Type*} {E : TreeEcon (Hist S T) I} (hκ : E.κ = nodeKappa e x0 f)
    {K : Hist S T → ℝ} {j : I} {a : Hist S T → ℝ} (ha : Feasible E K j a) {n : Hist S T}
    (hn : ¬ NodeOpen e x0 f n) : a n ≤ (1 - E.dep) * ain E j a n :=
  claims_of_closed ha (by rw [hκ]; exact ite_eq_right hn)

/-- When every household's plan is feasible, total claims carried out of a
closed node are at most the undepreciated part of those brought in, which is
the rule of `capOn`. -/
theorem closed_total {I : Type*} [Fintype I] {E : TreeEcon (Hist S T) I}
    (hκ : E.κ = nodeKappa e x0 f) {K : Hist S T → ℝ} {a : I → Hist S T → ℝ}
    (ha : ∀ j, Feasible E K j (a j)) {n : Hist S T} (hn : ¬ NodeOpen e x0 f n) :
    ∑ j, a j n ≤ (1 - E.dep) * ∑ j, ain E j (a j) n := by
  rw [mul_sum]
  exact sum_le_sum fun j _ => closed_claims hκ (ha j) hn

/-- **NEGATIVE: full depreciation.** With `dep = 1` a closed node carries
nothing out, so its children start with no claims. -/
theorem full_depreciation_NEGATIVE {I : Type*} {E : TreeEcon (Hist S T) I}
    (hκ : E.κ = nodeKappa e x0 f) (hd : E.dep = 1) {K : Hist S T → ℝ} {j : I} {a : Hist S T → ℝ}
    (ha : Feasible E K j a) {n : Hist S T} (hn : ¬ NodeOpen e x0 f n) : a n = 0 := by
  have h := closed_claims hκ ha hn
  rw [hd, sub_self, zero_mul] at h
  exact le_antisymm h (ha n).1

/-- **The law of shocks gives the tree's weights (PROVED).** With chances
that are positive for every shock, patience to the date times the chance of
the node satisfies the tree economy's `ProbWeights`. -/
theorem nodeProb_weights [Fintype S] [DecidableEq S] {I : Type*} {P : List S → S → ℝ}
    (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1) {E : TreeEcon (Hist S T) I}
    (htr : E.tr = histTree S T) {β : I → ℝ} (hβ : ∀ j, 0 < β j)
    (hπ : ∀ j n, E.π j n = β j ^ n.1.val * nodeProb P n) :
    ProbWeights E β (nodeProb P) := by
  refine ⟨hβ, fun n => ?_, fun n hn => ?_, fun m hm => ?_, fun j n => ?_⟩
  · have : ∀ h, 0 < histProb P h := fun h => by
      induction h with
      | nil => exact zero_lt_one
      | cons s h ih => exact mul_pos (hP h s) ih
    exact this _
  · rw [htr] at hn
    have h0 := (histTree S T).rank_root n hn
    obtain ⟨⟨t, ht⟩, v⟩ := n
    obtain rfl : t = 0 := h0
    exact nodeProb_root P v
  · rw [htr] at hm ⊢
    obtain ⟨n, hn⟩ := hm
    have hmT : m.1.val < T := by
      have h1 := (histTree S T).rank_par n m hn
      have h2 : n.1.val < T + 1 := n.1.isLt
      have h3 : n.1.val = m.1.val + 1 := h1
      omega
    rw [← nodeProb_sum hP1 m hmT]
    symm
    refine sum_bij (fun s _ => child m hmT s) (fun s _ => ?_) (fun s _ s' _ h => ?_)
      (fun n hn => ?_) fun s _ => rfl
    · exact mem_filter.2 ⟨mem_univ _, par_child m hmT s⟩
    · have := congrArg nodeList h
      rw [nodeList_child, nodeList_child] at this
      exact (List.cons.inj this).1
    · obtain ⟨s, hs⟩ := nodeList_par (mem_filter.1 hn).2
      refine ⟨s, mem_univ _, nodeList_injective ?_⟩
      rw [nodeList_child, hs]
  · rw [hπ, htr]; rfl

/-! ### The tree of histories the law can produce -/

/-- **The nodes are the histories the law can produce.** The possible shocks
may change with the history. -/
abbrev RHist (P : List S → S → ℝ) (T : ℕ) := {n : Hist S T // Reach P (nodeList n)}

theorem reach_par {P : List S → S → ℝ} {n m : Hist S T} (h : histPar n = some m)
    (hn : Reach P (nodeList n)) : Reach P (nodeList m) := by
  obtain ⟨s, hs⟩ := nodeList_par (T := T) h
  rw [hs] at hn
  exact hn.2

/-- The tree of reachable histories, with the parent of `histTree`. -/
def reachTree (P : List S → S → ℝ) (T : ℕ) : CompleteLoopTree.Tree (RHist P T) where
  par := fun n => (histPar n.1).pmap Subtype.mk fun _ hm => reach_par hm n.2
  rank := fun n => n.1.1.val
  rank_par := fun n m h => by
    obtain ⟨a, _, ha, rfl⟩ := Option.pmap_eq_some_iff.1 h
    exact (histTree S T).rank_par n.1 a ha
  rank_root := fun n h => (histTree S T).rank_root n.1 (Option.pmap_eq_none_iff.1 h)

theorem reachTree_par {P : List S → S → ℝ} {n m : RHist P T} :
    (reachTree P T).par n = some m ↔ (histTree S T).par n.1 = some m.1 := by
  show (histPar n.1).pmap Subtype.mk _ = some m ↔ histPar n.1 = some m.1
  rw [Option.pmap_eq_some_iff]
  constructor
  · rintro ⟨a, _, ha, rfl⟩; exact ha
  · exact fun h => ⟨m.1, m.2, h, rfl⟩

/-- **Any law of shocks gives the weights on its own tree (PROVED).** Every
reachable node has a positive chance, and the chances add up over the
reachable children, whatever shocks are possible after each history. -/
theorem reach_weights [Fintype S] {I : Type*} {P : List S → S → ℝ}
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    [Fintype (RHist P T)] [DecidableEq (RHist P T)] {E : TreeEcon (RHist P T) I}
    (htr : E.tr = reachTree P T) {β : I → ℝ} (hβ : ∀ j, 0 < β j)
    (hπ : ∀ j n, E.π j n = β j ^ n.1.1.val * nodeProb P n.1) :
    ProbWeights E β fun n => nodeProb P n.1 := by
  classical
  refine ⟨hβ, fun n => (histProb_pos_iff hP0 _).2 n.2, fun n hn => ?_, fun m hm => ?_,
    fun j n => ?_⟩
  · rw [htr] at hn
    have h0 := (reachTree P T).rank_root n hn
    obtain ⟨⟨⟨t, ht⟩, v⟩, hr⟩ := n
    obtain rfl : t = 0 := h0
    exact nodeProb_root P v
  · rw [htr] at hm ⊢
    obtain ⟨n, hn⟩ := hm
    have hmT : m.1.1.val < T := by
      have h1 := (reachTree P T).rank_par n m hn
      have h2 : n.1.1.val < T + 1 := n.1.1.isLt
      have h3 : n.1.1.val = m.1.1.val + 1 := h1
      omega
    show _ = nodeProb P m.1
    rw [← nodeProb_sum hP1 m.1 hmT,
      ← sum_subset (subset_univ (univ.filter fun s => 0 < P (nodeList m.1) s)) fun s _ hs => ?_]
    · symm
      refine sum_bij (fun s hs => ⟨child m.1 hmT s, by
        rw [nodeList_child]; exact ⟨(mem_filter.1 hs).2, m.2⟩⟩) (fun s hs => ?_)
        (fun s _ s' _ h => ?_) (fun n hn => ?_) fun s _ => rfl
      · exact mem_filter.2 ⟨mem_univ _, reachTree_par.2 (par_child m.1 hmT s)⟩
      · have := congrArg (fun n : RHist P T => nodeList n.1) h
        simp only [nodeList_child] at this
        exact (List.cons.inj this).1
      · obtain ⟨s, hs⟩ := nodeList_par (reachTree_par.1 (mem_filter.1 hn).2)
        have hr := n.2
        rw [hs] at hr
        refine ⟨s, mem_filter.2 ⟨mem_univ _, hr.1⟩, Subtype.ext (nodeList_injective ?_)⟩
        rw [nodeList_child, hs]
    · have h0 : P (nodeList m.1) s = 0 :=
        le_antisymm (not_lt.1 fun h => hs (mem_filter.2 ⟨mem_univ _, h⟩)) (hP0 _ _)
      show histProb P (nodeList (child m.1 hmT s)) = 0
      rw [nodeList_child]
      show P (nodeList m.1) s * _ = 0
      rw [h0, zero_mul]
  · rw [hπ, htr]; rfl

end TreeJoin

/-! ## The milestone chain under risk -/

section Chain

open CompleteLoopOneChain CompleteLoopRationed CompleteLoopJoins CompleteLoopSavingWorkers
  CompleteLoopProduction CompleteLoopCapitalRange
  EndogenousLoopGaps

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]
  {S : Type*} (e : S → Disturbance) (x0 : InstitutionalState) (f : LevyRule S)

/-- The levy set at date `t` on the shock path `ω`, before shock `ω t`. -/
def levyOn (ω : ℕ → S) (t : ℕ) : ℕ :=
  f (prefixList t ω) (stateAt e x0 f (prefixList t ω))

/-- What household `j` owes under the single chain's wage levy: its labour
share of the levy. -/
noncomputable def owedL (E : Econ I κ J) (u : ℝ) (lev : ℕ) (L : ℕ → ℝ) (j : I) (t : ℕ) : ℝ :=
  E.ℓ j * (u * lev * outR E.P (L t))

/-- The links on the economy's side at date `t`: what each household owes,
never negative, adding up to the levy, and taken out of its gross wages to
give its net wages; the levy as a share `u` of output per unit of funding,
compute at its market price, positive net wages and goods balance. -/
def EconLinks (E : Econ I κ J) (u : ℝ) (lev : ℕ) (L : ℕ → ℝ) (t : ℕ) : Prop :=
  ((∀ j, 0 ≤ owedL E u lev L j t) ∧ ∑ j, owedL E u lev L j t = u * lev * outR E.P (L t) ∧
    ∀ j, E.ℓ j * WwL E L t
      = E.ℓ j * ((1 - E.P.α - E.P.γ) * outR E.P (L t)) - owedL E u lev L j t) ∧
  E.lam t = u * lev ∧
  (ClearsAt E.P (L t) (clearPC E.P (L t)).1 (clearPC E.P (L t)).2 ∧
    (clearPC E.P (L t)).1 * (clearPC E.P (L t)).2 = E.P.γ * outR E.P (L t) ∧
    0 ≤ rent E.P (L t) ∧ (0 < rent E.P (L t) ↔ ¬ computeAt E.P (L t) ≤ capTot E.P)) ∧
  0 < WwL E L t ∧
  ((∑ j, cjL E L j t) + L (t + 1) + u * lev * outR E.P (L t)
      + (clearPC E.P (L t)).1 * (clearPC E.P (L t)).2
    = outR E.P (L t) + (1 - E.P.δ) * L t)

/-- The links on the institution's side at date `t` of the shock path `ω`:
the event and the repair, evidence, recognition, open financing, and the
institution in its viable set and in the OWRV kernel. -/
def InstLinks (ω : ℕ → S) (t : ℕ) : Prop :=
  stateAt e x0 f (prefixList (t + 1) ω)
    = riskStep x0 (stateAt e x0 f (prefixList t ω)) (levyOn e x0 f ω t) (e (ω t)) ∧
  KEvidence (stateAt e x0 f (prefixList t ω)) ∧
  ((stateAt e x0 f (prefixList t ω)).spec = x0.spec ∧
    InteroperableUnder (stateAt e x0 f (prefixList t ω)).standard
      (stateAt e x0 f (prefixList t ω)).spec (stateAt e x0 f (prefixList t ω)).financingSpec) ∧
  FinancingOpen (stateAt e x0 f (prefixList t ω)) ∧
  (InstitutionalViability (stateAt e x0 f (prefixList t ω)) ∧
    stateAt e x0 f (prefixList t ω) ∈ OWRV.RecursiveViability.Kern institutionalSys)

/-- The milestone chain at date `t` of the shock path `ω`. -/
def RiskChainAt (E : Econ I κ J) (u : ℝ) (ω : ℕ → S) (L : ℕ → ℝ) (t : ℕ) : Prop :=
  EconLinks E u (levyOn e x0 f ω t) L t ∧ InstLinks e x0 f ω t

variable {e x0 f}

theorem instLinks_iff (ω : ℕ → S) (t : ℕ) :
    InstLinks e x0 f ω t ↔ InstitutionalViability (stateAt e x0 f (prefixList t ω)) := by
  refine ⟨fun h => h.2.2.2.2.1, fun h => ⟨rfl, h.1, ⟨?_, h.2.1.2.2.2.2.1⟩, viable_open h, h,
    viable_subset_kernel h⟩⟩
  obtain ⟨t', g, i, v, o, sa, st, F, b, cv, ca, cp, cm, hx⟩ :=
    stateAt_charter (e := e) (x0 := x0) (f := f) (prefixList t ω)
  rw [hx]

/-- The economy's links hold at every date when its levy share is the levy
that was set, whatever happens to the institution. -/
theorem econLinks_of {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar) {L : ℕ → ℝ}
    (hP : OneProps E L) {u : ℝ} {lev t : ℕ} (hlam : E.lam t = u * lev) :
    EconLinks E u lev L t := by
  obtain ⟨-, -, hall⟩ := hP
  obtain ⟨hK, -, -, -, -, hgoods, -, -⟩ := hall t
  have hY := H.out
  have hout := outR_pos H.reg hK
  obtain ⟨hc, -, -, hnn, hrent⟩ := clearing_at H.reg hK
  refine ⟨⟨fun j => ?_, ?_, fun j => ?_⟩, hlam,
    ⟨hc, compute_share H.reg H.shares hK, hnn, hrent⟩, H.toPrim.wg_pos t hK, ?_⟩
  · unfold owedL
    rw [← hlam]
    exact mul_nonneg (H.ℓ_nonneg j) (mul_nonneg (H.lam_nonneg t) hout.le)
  · unfold owedL
    rw [← Finset.sum_mul, H.ℓ_sum, one_mul]
  · unfold owedL WwL fL fR capI
    rw [hY, hlam]
    ring
  · rw [compute_share H.reg H.shares hK, hgoods]
    unfold fL fR
    rw [hY, hlam]
    ring

/-- **The old chain is the special case (PROVED).** Under the Stage 1862
levy, the chain under risk on a shock path holds together with the core's
`OneChainAt` on that path's disturbances. -/
theorem riskChain_maintenance {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar)
    {u : ℝ} (ω : ℕ → S) (hlam : E.lam = lamI u x0 fun k => e (ω k))
    (hx0 : InstitutionalViability x0) {L : ℕ → ℝ} (hP : OneProps E L) (t : ℕ) :
    RiskChainAt e x0 maintenanceRule E u ω L t ∧ OneChainAt E u x0 (fun k => e (ω k)) L t := by
  have hs := (maintenance_eq_instPath (e := e) (x0 := x0) ω t).2
  refine ⟨⟨econLinks_of H hP ?_, (instLinks_iff ω t).2 ?_⟩, chain_of_plain H hlam hx0 hP t⟩
  · rw [hlam]
    unfold lamI levyOn
    rw [hs]
    rfl
  · rw [hs]
    exact instPath_viable x0 hx0 _ t

/-- **The milestone chain under risk (PROVED).** The conditions are on
technology, patience and the levy alone (`Plain`); the capital range comes
out of the proof. The levy plan `g` fixes each date's levy before any shock.
Then one equilibrium capital path serves every shock path. The economy's
links hold on it at every date. The whole chain holds up to date `n` exactly
when no repair has failed, which has the survival chance, and it holds
forever for sure exactly when the levy covers the largest cost with positive
chance at every reachable history. Households plan here as if financing
stays open. -/
theorem risk_chain [Nonempty I] [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar) {u : ℝ} (g : ℕ → ℕ)
    (hlam : E.lam = fun t => u * g t) (hx0 : InstitutionalViability x0)
    {P : List S → S → ℝ} (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1) :
    ∃ m M s0 L, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧ s0 < 1 ∧ RangeClosed E m M s0 L ∧
      (∀ t, EconLinks E u (g t) L t) ∧
      (∀ (ω : ℕ → S) n, (∀ t ≤ n, RiskChainAt e x0 (fun h _ => g h.length) E u ω L t) ↔
        Unbroken e x0 (fun h _ => g h.length) (prefixList n ω)) ∧
      (∀ n, (trajLaw P hP0 hP1 {ω | ∀ t ≤ n,
          RiskChainAt e x0 (fun h _ => g h.length) E u ω L t}).toReal
        = surv e x0 (fun h _ => g h.length) P n []) ∧
      (trajLaw P hP0 hP1 {ω | ∀ t, RiskChainAt e x0 (fun h _ => g h.length) E u ω L t} = 1 ↔
        ∀ h, Reach P h → worstCost e x0 (fun h _ => g h.length) P h ≤ g h.length) := by
  obtain ⟨m, M, s0, L, h1, h2, h3, h4, hR⟩ := one_chain_from_primitives H.toPrim H.δ_pos
    (by rw [H.out]; exact outR_ratio_zero H.reg H.shares)
    (by rw [H.out]; exact outR_ratio_inf H.reg H.shares)
  have hE : ∀ t, EconLinks E u (g t) L t := fun t => by
    have H' : Plain (withCap E s0) lbar := ⟨H.reg, H.out, H.δ_pos, H.β_lt_one, H.σ_pos,
      H.σ_ne_one, H.ℓ_nonneg, H.ℓ_sum, H.lam_nonneg, H.lam_le, H.levy⟩
    exact econLinks_of H' (hR.2 s0 le_rfl h4).2.1 (congrFun hlam t)
  have hiff : ∀ (ω : ℕ → S) t, RiskChainAt e x0 (fun h _ => g h.length) E u ω L t ↔
      InstitutionalViability (stateAt e x0 (fun h _ => g h.length) (prefixList t ω)) := by
    intro ω t
    unfold RiskChainAt levyOn
    rw [instLinks_iff]
    show EconLinks E u (g (prefixList t ω).length) L t ∧ _ ↔ _
    rw [prefixList_length]
    exact and_iff_right (hE t)
  refine ⟨m, M, s0, L, h1, h2, h3, h4, hR, hE, fun ω n => ?_, fun n => ?_, ?_⟩
  · simp only [hiff]; exact (unbroken_iff hx0 ω n).symm
  · simp only [hiff]; exact survival_chance hP0 hP1 hx0 n
  · simp only [hiff]; exact certain_iff hP0 hP1 hx0

end Chain

/-! ## NEGATIVE: what does not protect the institution -/

section Negatives

variable {S : Type*} [Fintype S] {e : S → Disturbance} {x0 : InstitutionalState}

/-- **NEGATIVE: a cost that keeps coming.** If budget cuts come with chance
at least `p > 0` at every reachable history, a levy that stays below twice
the starting administrative cost fails at some date with probability one. -/
theorem recurring_cost_NEGATIVE [MeasurableSpace S] [MeasurableSingletonClass S]
    (hx0 : InstitutionalViability x0) {P : List S → S → ℝ}
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1) {p : ℝ} (hp0 : 0 < p)
    (hcut : ∀ h, Reach P h → p ≤ ∑ s, if e s = Disturbance.budgetCut then P h s else 0)
    (f : LevyRule S) (hf : ∀ h, f h (stateAt e x0 f h) < 2 * adminCost x0) :
    trajLaw P hP0 hP1 {ω | ∀ t, InstitutionalViability (stateAt e x0 f (prefixList t ω))} = 0 := by
  have hle : ∀ h, (∑ s, if e s = Disturbance.budgetCut then P h s else 0)
      ≤ failChance e x0 f P h := by
    intro h
    rw [failChance_eq]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : e s = Disturbance.budgetCut
    · have hc : ¬ Covered e x0 f h s := by
        have h1 := hf h
        have h2 := adminCost_ge (e := e) (x0 := x0) f h
        unfold Covered repairCost
        rw [adminCost_disturbed, hs]
        simp only [disturbedState, reduceCtorEq, ite_false]
        omega
      rw [ite_eq_left hs, ite_eq_right hc]
    · rw [ite_eq_right hs]; split_ifs; exacts [le_rfl, hP0 h s]
  have hp1 : p ≤ 1 := by
    refine (hcut [] trivial).trans ?_
    rw [← hP1 []]
    exact sum_le_sum fun s _ => by split_ifs; exacts [le_rfl, hP0 [] s]
  exact fails_eventually hP0 hP1 hx0 hp0 hp1 fun h hr _ => (hcut h hr).trans (hle h)

/-- **A levy below the expected cost can fail (PROVED)**, from Stage 1192's
`negative_expectation_positive_mass`. -/
theorem below_mean_can_fail {P : List S → S → ℝ} (hP0 : ∀ h s, 0 ≤ P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (f : LevyRule S) (h : List S)
    (hlt : (f h (stateAt e x0 f h) : ℝ) < meanCost e x0 f P h) : 0 < failChance e x0 f P h := by
  refine StochasticComputeSolvency.negative_expectation_positive_mass _ _ ⟨hP0 h, hP1 h⟩ ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hP1 h, one_mul]
  unfold meanCost at hlt
  linarith

end Negatives

/-! ## Witness -/

section Witness

open CompleteLoopOneChain CompleteLoopRationed CompleteLoopCapitalRange

/-- The shock without a cost after a history: drift of the common standard,
unless the last shock was one. -/
def mild (h : List Disturbance) : Disturbance :=
  if h.head? = some Disturbance.standardDrift then Disturbance.none else Disturbance.standardDrift

theorem mild_ne (h : List Disturbance) : mild h ≠ Disturbance.budgetCut := by
  unfold mild; split_ifs <;> decide

/-- **The witness law.** A budget cut with chance `c`, otherwise the mild
shock, which depends on the history. -/
noncomputable def cutLaw (c : ℝ) (h : List Disturbance) (d : Disturbance) : ℝ :=
  if d = Disturbance.budgetCut then c else if d = mild h then 1 - c else 0

theorem cutLaw_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h d) : 0 ≤ cutLaw c h d := by
  unfold cutLaw; split_ifs <;> linarith

theorem sum_cutLaw (c : ℝ) (h : List Disturbance) (F : Disturbance → ℝ) :
    ∑ d, cutLaw c h d * F d = c * F Disturbance.budgetCut + (1 - c) * F (mild h) := by
  have e1 : ∀ d, cutLaw c h d * F d = (if d = Disturbance.budgetCut then c * F d else 0)
      + (if d = mild h then (1 - c) * F d else 0) := by
    intro d
    unfold cutLaw
    by_cases h1 : d = Disturbance.budgetCut
    · subst h1; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (mild_ne h).symm, add_zero]
    · rw [ite_eq_right h1, ite_eq_right h1]; split_ifs <;> simp
  rw [sum_congr rfl fun d _ => e1 d, sum_add_distrib, sum_ite_eq' univ, sum_ite_eq' univ]
  simp

theorem cutLaw_sum (c : ℝ) (h) : ∑ d, cutLaw c h d = 1 := by
  have := sum_cutLaw c h fun _ => 1
  simp only [mul_one] at this
  rw [this]; ring

/-- Under the witness law only cuts and mild shocks are drawn. -/
theorem cutLaw_support {c : ℝ} {h : List Disturbance} {d : Disturbance} (hd : 0 < cutLaw c h d) :
    d = Disturbance.budgetCut ∨ d = mild h := by
  by_contra hn
  push Not at hn
  unfold cutLaw at hd
  rw [ite_eq_right hn.1, ite_eq_right hn.2] at hd
  exact lt_irrefl _ hd

theorem mild_disturbed (h : List Disturbance) (x : InstitutionalState) :
    repairCost x (mild h) = 2 * adminCost x - x.budget := by
  unfold mild; split_ifs <;> rfl

theorem mild_ne_surge (h : List Disturbance) : mild h ≠ Disturbance.costSurge := by
  unfold mild; split_ifs <;> decide

/-- On reachable histories of the witness law the administrative cost is 100. -/
theorem wit_cost {c : ℝ} (f : LevyRule Disturbance) : ∀ h, Reach (cutLaw c) h →
    adminCost (stateAt id canonicalInstitutionalState f h) = 100
  | [], _ => rfl
  | d :: h, hr => by
      show adminCost (riskStep _ _ _ _) = 100
      rw [adminCost_riskStep, adminCost_disturbed, wit_cost f h hr.2, ite_eq_right]
      rcases cutLaw_support hr.1 with h1 | h1
      · rw [h1]; decide
      · rw [h1]; exact mild_ne_surge h

/-- The realised cost of a cut is 200. -/
theorem wit_cut {c : ℝ} (f : LevyRule Disturbance) {h} (hr : Reach (cutLaw c) h) :
    repairCost (stateAt id canonicalInstitutionalState f h) Disturbance.budgetCut = 200 := by
  show 2 * adminCost (stateAt id canonicalInstitutionalState f h) - 0 = 200
  rw [wit_cost f h hr]

/-- The realised cost of a mild shock is at most 100 at a viable state. -/
theorem wit_mild {c : ℝ} (f : LevyRule Disturbance) {h} (hr : Reach (cutLaw c) h)
    (hU : Unbroken id canonicalInstitutionalState f h) :
    repairCost (stateAt id canonicalInstitutionalState f h) (mild h) ≤ 100 := by
  have hv : InstitutionalViability (stateAt id canonicalInstitutionalState f h) := by
    cases h with
    | nil => exact canonical_institutional_viability
    | cons s h => exact (viable_cons_iff canonical_institutional_viability h s).1.2 hU.1
  have hb : adminCost (stateAt id canonicalInstitutionalState f h) ≤ _ := hv.2.1.2.2.2.2.2.2
  rw [mild_disturbed, wit_cost f h hr] at *
  omega

/-- When the levy covers a mild shock and not a cut, the next repair fails
with the chance of a cut. -/
theorem wit_failChance {c : ℝ} (f : LevyRule Disturbance) {h} (hr : Reach (cutLaw c) h)
    (hlo : repairCost (stateAt id canonicalInstitutionalState f h) (mild h)
      ≤ f h (stateAt id canonicalInstitutionalState f h))
    (hhi : f h (stateAt id canonicalInstitutionalState f h) < 200) :
    failChance id canonicalInstitutionalState f (cutLaw c) h = c := by
  have h1 := sum_cutLaw c h fun d => if Covered id canonicalInstitutionalState f h d then 0 else 1
  rw [failChance_eq]
  rw [ite_eq_right (show ¬ Covered id canonicalInstitutionalState f h Disturbance.budgetCut by
      unfold Covered; rw [id, wit_cut f hr]; omega),
    ite_eq_left (show Covered id canonicalInstitutionalState f h (mild h) from hlo)] at h1
  rw [mul_one, mul_zero, add_zero] at h1
  exact Eq.trans (sum_congr rfl fun d _ => by split_ifs <;> simp) h1

/-- **The witness economy**: the capital range file's yearly numbers
(`CompleteLoopCapitalRange.ordP`), with a flat levy of `n`. One unit of
funding costs `1/10000` of output, whatever `n` is, so economies with
different `n` differ in the levy alone. -/
noncomputable def witR (n : ℕ) : Econ (Fin 2) (Fin 1) (Fin 1) where
  P := ordP
  σ := fun _ => 2
  ℓ := fun _ => 1 / 2
  Y := outR ordP
  lam := fun _ => 1 / 10000 * n
  shi := 0

theorem witR_plain {n : ℕ} (hn : n ≤ 200) : Plain (witR n) (1 / 50) where
  reg := ordP_regular
  out := rfl
  δ_pos := by norm_num [witR, ordP]
  β_lt_one := fun j => by fin_cases j <;> norm_num [witR, ordP]
  σ_pos := fun _ => by norm_num [witR]
  σ_ne_one := fun _ => by norm_num [witR]
  ℓ_nonneg := fun _ => by norm_num [witR]
  ℓ_sum := by simp [witR]
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 10000 * n; positivity
  lam_le := fun _ => by
    have h : (n : ℝ) ≤ 200 := by exact_mod_cast hn
    show (1 / 10000 : ℝ) * n ≤ 1 / 50
    linarith
  levy := by norm_num [witR, ordP]

theorem quarter0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
theorem quarter1 : (1 : ℝ) / 4 ≤ 1 := by norm_num

/-- **Witness with a chance of failure.** A history-dependent law that cuts
the budget with chance `1/4`, and a levy of 150, which costs 1.5% of output.
The mild shock costs at most 100 and the cut 200. One equilibrium path of the
yearly economy serves every shock path, the chain holds up to date `n` with
chance `(3/4)^n`, and it holds forever with probability zero. -/
theorem risk_witness :
    ∃ m M s0 L, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ s0 < 1 ∧ RangeClosed (witR 150) m M s0 L ∧
      (∀ t, EconLinks (witR 150) (1 / 10000) 150 L t) ∧
      (∀ n, (trajLaw (cutLaw (1 / 4)) (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _)
        {ω | ∀ t ≤ n, RiskChainAt id canonicalInstitutionalState (fun _ _ => 150)
          (witR 150) (1 / 10000) ω L t}).toReal = (3 / 4) ^ n) ∧
      trajLaw (cutLaw (1 / 4)) (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _)
        {ω | ∀ t, RiskChainAt id canonicalInstitutionalState (fun _ _ => 150)
          (witR 150) (1 / 10000) ω L t} = 0 := by
  have hv := canonical_institutional_viability
  have hfc : ∀ h, Reach (cutLaw (1 / 4)) h →
      Unbroken id canonicalInstitutionalState (fun _ _ => 150) h →
      failChance id canonicalInstitutionalState (fun _ _ => 150) (cutLaw (1 / 4)) h = 1 / 4 :=
    fun h hr hU => wit_failChance _ hr ((wit_mild _ hr hU).trans (by norm_num)) (by norm_num)
  obtain ⟨m, M, s0, L, a1, a2, a3, a4, h2, h3, -, h5, -⟩ := risk_chain (e := id)
    (x0 := canonicalInstitutionalState) (u := 1 / 10000) (witR_plain (n := 150) (by norm_num))
    (fun _ => 150) rfl hv
    (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum (1 / 4))
  refine ⟨m, M, s0, L, a1, a2, a3, a4, h2, h3, fun n => ?_, ?_⟩
  · rw [h5 n]
    have hle := surv_le (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum (1 / 4)) quarter1
      (fun h hr hU => (hfc h hr hU).ge) n [] trivial trivial
    have hge := surv_ge (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum (1 / 4)) quarter1
      (fun h hr hU => (hfc h hr hU).le) n [] trivial trivial
    rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num]
    exact le_antisymm hle hge
  · have h0 := fails_eventually (e := id) (x0 := canonicalInstitutionalState) (f := fun _ _ => 150)
      (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum (1 / 4)) hv
      (by norm_num : (0 : ℝ) < 1 / 4) quarter1 fun h hr hU => (hfc h hr hU).ge
    have hsub : {ω : ℕ → Disturbance | ∀ t, RiskChainAt id canonicalInstitutionalState
        (fun _ _ => 150) (witR 150) (1 / 10000) ω L t} ⊆ {ω | ∀ t, InstitutionalViability
          (stateAt id canonicalInstitutionalState (fun _ _ => 150) (prefixList t ω))} :=
      fun ω hω t => (instLinks_iff ω t).1 (hω t).2
    exact measure_mono_null hsub h0

/-- **Witness of certain survival, and its price.** The same economy and the
same shocks with a levy of 200, which costs 2% of output. It covers the
largest cost, so the whole chain holds forever with probability one. The
price is half a percent of output: at any capital, the first date's
included, households are left with `1/200` of output less than under the
levy of 150. -/
theorem certain_witness :
    (∃ m M s0 L, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ s0 < 1 ∧ RangeClosed (witR 200) m M s0 L ∧
      trajLaw (cutLaw (1 / 4)) (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _)
        {ω | ∀ t, RiskChainAt id canonicalInstitutionalState (fun _ _ => 200)
          (witR 200) (1 / 10000) ω L t} = 1) ∧
    ∀ t K, 0 < K → fR (witR 200) t K = fR (witR 150) t K - outR ordP K / 200 ∧
      fR (witR 200) t K < fR (witR 150) t K := by
  constructor
  swap
  · intro t K hK
    have hpos := outR_pos ordP_regular hK
    have he : fR (witR 200) t K = fR (witR 150) t K - outR ordP K / 200 := by
      simp only [fR, witR]; push_cast; ring
    exact ⟨he, by rw [he]; linarith⟩
  obtain ⟨m, M, s0, L, a1, a2, a3, a4, h2, -, -, -, h6⟩ := risk_chain (e := id)
    (x0 := canonicalInstitutionalState) (u := 1 / 10000) (witR_plain (n := 200) le_rfl)
    (fun _ => 200) rfl canonical_institutional_viability
    (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum (1 / 4))
  refine ⟨m, M, s0, L, a1, a2, a3, a4, h2,
    h6.2 fun h hr => (worst_le_iff (f := fun _ _ => 200) h).2 fun s hs => ?_⟩
  show repairCost (stateAt id canonicalInstitutionalState (fun _ _ => 200) h) s ≤ 200
  rcases cutLaw_support hs with rfl | rfl
  · rw [wit_cut _ hr]
  · rw [mild_disturbed, wit_cost _ h hr]; omega

/-- **Witness of reopening.** With the levy 150, a cut at the first date
closes financing, and the same levy reopens it at the next date if nothing
else happens. -/
theorem reopen_witness :
    ¬ FinancingOpen (stateAt id canonicalInstitutionalState (fun _ _ => 150)
        [Disturbance.budgetCut]) ∧
      InstitutionalViability (stateAt id canonicalInstitutionalState (fun _ _ => 150)
        [Disturbance.none, Disturbance.budgetCut]) := by
  have hv := canonical_institutional_viability
  exact ⟨fun h => absurd ((viable_cons_iff hv [] Disturbance.budgetCut).2.1 h) (by decide),
    (viable_cons_iff hv [Disturbance.budgetCut] Disturbance.none).1.2 (by decide)⟩

open CompleteLoopTree in
/-- The witness tree: one date of shocks, `true` a budget cut with chance
`1/4` and `false` no disturbance, the levy 150, one household that brings in
claims of 2, unit return and income, and depreciation `1/2` at a closed node. -/
noncomputable def treeW : TreeEcon (Hist Bool 1) Unit where
  tr := histTree Bool 1
  K0 := 2
  R := fun _ _ => 1
  y := fun _ _ _ => 1
  F0 := fun _ => 2
  π := fun _ n => (1 / 2) ^ n.1.val * nodeProb (fun _ b => if b then 1 / 4 else 3 / 4) n
  u := fun _ c => c
  κ := nodeKappa (fun b => if b then Disturbance.budgetCut else Disturbance.none)
    canonicalInstitutionalState (fun _ _ => 150)
  dep := 1 / 2

open CompleteLoopTree in
/-- The root of the witness tree. -/
def rootW : Hist Bool 1 := ⟨⟨0, by norm_num⟩, Fin.elim0⟩

open CompleteLoopTree in
/-- **Witness on the tree.** The shock law gives the weights of `ProbWeights`.
The node after a cut is closed and the other is open. A plan that carries
one unit out of the root is feasible with half a unit out of the closed node,
and no feasible plan with that start carries more out there. The open node
allows a full unit. -/
theorem tree_witness :
    ProbWeights treeW (fun _ => 1 / 2) (nodeProb fun _ b => if b then 1 / 4 else 3 / 4) ∧
    treeW.κ (child rootW Nat.one_pos true) = 0 ∧ treeW.κ (child rootW Nat.one_pos false) = 1 ∧
    (∃ a, Feasible treeW 0 () a ∧ a rootW = 1 ∧ a (child rootW Nat.one_pos true) = 1 / 2 ∧
      a (child rootW Nat.one_pos false) = 1) ∧
    ∀ a, Feasible treeW 0 () a → a rootW = 1 → a (child rootW Nat.one_pos true) ≤ 1 / 2 := by
  have hv := canonical_institutional_viability
  have hk1 : treeW.κ (child rootW Nat.one_pos true) = 0 :=
    (nodeKappa_child hv rootW Nat.one_pos true).trans (ite_eq_right (by decide))
  have hk0 : treeW.κ (child rootW Nat.one_pos false) = 1 :=
    (nodeKappa_child hv rootW Nat.one_pos false).trans (ite_eq_left (by decide))
  have hpar : ∀ b, treeW.tr.par (child rootW Nat.one_pos b) = some rootW :=
    par_child rootW Nat.one_pos
  have hkr : treeW.κ rootW = 1 := ite_eq_left (viable_open hv)
  have hkpar : treeW.tr.par rootW = none := rfl
  refine ⟨nodeProb_weights (fun _ b => by cases b <;> norm_num) (fun _ => by norm_num) rfl
    (fun _ => by norm_num) fun _ _ => rfl, hk1, hk0,
    ⟨fun n => if n.1.val = 0 then 1 else if treeW.κ n = 0 then 1 / 2 else 1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n
    rcases hp : treeW.tr.par n with _ | m
    · have hn : n.1.val = 0 := (histTree Bool 1).rank_root n hp
      have hroot : n = rootW := nodeList_injective (List.length_eq_zero_iff.1
        ((nodeList_length n).trans hn))
      subst hroot
      simp only [capA, capOf, Vof, ain, hkpar, hkr]
      norm_num [treeW, rootW]
    · have hm : n.1.val = m.1.val + 1 := (histTree Bool 1).rank_par n m hp
      have hm0 : m.1.val = 0 := by have := n.1.isLt; omega
      have hn0 : n.1.val ≠ 0 := by omega
      simp only [capA, capOf, Vof, ain, hp, hm0, hn0, ite_true, ite_false]
      have hk : treeW.κ n = 0 ∨ treeW.κ n = 1 := by
        show nodeKappa _ _ _ n = 0 ∨ nodeKappa _ _ _ n = 1
        unfold nodeKappa; split_ifs <;> simp
      rcases hk with h | h <;> rw [h] <;> norm_num [treeW]
  · rfl
  · show (if (0 + 1 : ℕ) = 0 then (1 : ℝ) else if treeW.κ _ = 0 then 1 / 2 else 1) = 1 / 2
    rw [hk1]; norm_num
  · show (if (0 + 1 : ℕ) = 0 then (1 : ℝ) else if treeW.κ _ = 0 then 1 / 2 else 1) = 1
    rw [hk0]; norm_num
  · intro a ha h1
    have h := ((ha (child rootW Nat.one_pos true)).2).trans (min_le_left _ _)
    simp only [ain, hpar, hk1, h1] at h
    norm_num [treeW] at h ⊢
    linarith

open CompleteLoopTree in
/-- **Witness: a law whose possible shocks change with the history.** `cutLaw`
draws the cut or a mild shock that depends on the last one. On the tree of its
own histories, at any length `T`, it gives the weights of `ProbWeights` for
every tree economy with those weights. On the tree of all histories of the
eight disturbances it does not, since a cost surge has chance zero. -/
theorem reach_witness (T : ℕ) {I : Type*} [Nonempty I] {β : I → ℝ} (hβ : ∀ j, 0 < β j)
    [Fintype (RHist (cutLaw (1 / 4)) (T + 1))] [DecidableEq (RHist (cutLaw (1 / 4)) (T + 1))]
    {E : TreeEcon (RHist (cutLaw (1 / 4)) (T + 1)) I} (htr : E.tr = reachTree _ _)
    (hπ : ∀ j n, E.π j n = β j ^ n.1.1.val * nodeProb (cutLaw (1 / 4)) n.1) :
    ProbWeights E β (fun n => nodeProb (cutLaw (1 / 4)) n.1) ∧
    (∀ n : RHist (cutLaw (1 / 4)) (T + 1), 0 < nodeProb (cutLaw (1 / 4)) n.1) ∧
    ∃ n : Hist Disturbance (T + 1), nodeProb (cutLaw (1 / 4)) n = 0 := by
  have hw := reach_weights (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum (1 / 4)) htr hβ hπ
  refine ⟨hw, hw.p_pos, child ⟨⟨0, by omega⟩, Fin.elim0⟩ (Nat.succ_pos T) Disturbance.costSurge, ?_⟩
  unfold nodeProb
  rw [nodeList_child]
  show cutLaw (1 / 4) _ Disturbance.costSurge * _ = 0
  rw [show cutLaw (1 / 4) (nodeList _) Disturbance.costSurge = 0 from ?_, zero_mul]
  unfold cutLaw
  rw [ite_eq_right (by decide), ite_eq_right (mild_ne_surge _).symm]

/-- The levy equal to the expected cost, rounded up: the cut costs 200, the
mild shock what the budget leaves uncovered, each with chance `1/2`. -/
noncomputable def meanRule : LevyRule Disturbance := fun h x =>
  ⌈∑ d, cutLaw (1 / 2) h d * (repairCost x d : ℝ)⌉₊

/-- **NEGATIVE: a levy equal to the expected cost is not enough.** It covers
the mean at every history and still survives to date `n` with chance only
`(1/2)^n`, and forever with probability zero. -/
theorem mean_levy_NEGATIVE :
    (∀ h, meanCost id canonicalInstitutionalState meanRule (cutLaw (1 / 2)) h
      ≤ meanRule h (stateAt id canonicalInstitutionalState meanRule h)) ∧
    (∀ n, surv id canonicalInstitutionalState meanRule (cutLaw (1 / 2)) n [] = (1 / 2) ^ n) ∧
    trajLaw (cutLaw (1 / 2)) (cutLaw_nonneg (by norm_num) (by norm_num)) (cutLaw_sum _)
      {ω | ∀ t, InstitutionalViability
        (stateAt id canonicalInstitutionalState meanRule (prefixList t ω))} = 0 := by
  have hv := canonical_institutional_viability
  have hfc : ∀ h, Reach (cutLaw (1 / 2)) h → Unbroken id canonicalInstitutionalState meanRule h →
      failChance id canonicalInstitutionalState meanRule (cutLaw (1 / 2)) h = 1 / 2 := by
    intro h hr hU
    have hm := wit_mild _ hr hU
    have hval : meanRule h (stateAt id canonicalInstitutionalState meanRule h)
        = ⌈(1 / 2 : ℝ) * ((200 : ℕ) : ℝ) + (1 - 1 / 2) * ((repairCost
          (stateAt id canonicalInstitutionalState meanRule h) (mild h) : ℕ) : ℝ)⌉₊ := by
      unfold meanRule
      rw [sum_cutLaw]
      have := wit_cut meanRule hr
      unfold meanRule at this
      rw [this]
    have hm' : ((repairCost (stateAt id canonicalInstitutionalState meanRule h) (mild h) : ℕ) : ℝ)
        ≤ 100 := by exact_mod_cast hm
    refine wit_failChance _ hr ?_ ?_ <;> rw [hval]
    · have := Nat.le_ceil ((1 / 2 : ℝ) * ((200 : ℕ) : ℝ) + (1 - 1 / 2) * ((repairCost
          (stateAt id canonicalInstitutionalState meanRule h) (mild h) : ℕ) : ℝ))
      have h2 : ((repairCost (stateAt id canonicalInstitutionalState meanRule h) (mild h) : ℕ) : ℝ)
          ≤ (1 / 2 : ℝ) * ((200 : ℕ) : ℝ) + (1 - 1 / 2) * ((repairCost
          (stateAt id canonicalInstitutionalState meanRule h) (mild h) : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast h2.trans this
    · refine lt_of_le_of_lt (Nat.ceil_le (n := 150).2 ?_) (by norm_num)
      push_cast; linarith
  have h0 : ∀ h d, 0 ≤ cutLaw (1 / 2) h d := cutLaw_nonneg (by norm_num) (by norm_num)
  refine ⟨fun h => Nat.le_ceil _, fun n => le_antisymm ?_ ?_,
    fails_eventually _ _ hv (p := 1 / 2) (by norm_num) (by norm_num)
      fun h hr hU => (hfc h hr hU).ge⟩
  · have := surv_le h0 (cutLaw_sum _) (p := 1 / 2) (by norm_num)
      (fun h hr hU => (hfc h hr hU).ge) n [] trivial trivial
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  · have := surv_ge h0 (cutLaw_sum _) (p := 1 / 2) (by norm_num)
      (fun h hr hU => (hfc h hr hU).le) n [] trivial trivial
    rwa [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this

end Witness

end CompleteLoopRepairRisk

#print axioms CompleteLoopRepairRisk.sameCharter_refl
#print axioms CompleteLoopRepairRisk.sameCharter_disturbed
#print axioms CompleteLoopRepairRisk.sameCharter_failed
#print axioms CompleteLoopRepairRisk.sameCharter_full
#print axioms CompleteLoopRepairRisk.sameCharter_step
#print axioms CompleteLoopRepairRisk.renewed_viable
#print axioms CompleteLoopRepairRisk.covered_viable
#print axioms CompleteLoopRepairRisk.failed_closes
#print axioms CompleteLoopRepairRisk.viable_open
#print axioms CompleteLoopRepairRisk.failed_budget
#print axioms CompleteLoopRepairRisk.repair_iff
#print axioms CompleteLoopRepairRisk.stateAt_charter
#print axioms CompleteLoopRepairRisk.viable_cons_iff
#print axioms CompleteLoopRepairRisk.unbroken_iff
#print axioms CompleteLoopRepairRisk.reach_tail
#print axioms CompleteLoopRepairRisk.evalHist_mono
#print axioms CompleteLoopRepairRisk.evalHist_pos
#print axioms CompleteLoopRepairRisk.evalHist_zero
#print axioms CompleteLoopRepairRisk.failChance_eq
#print axioms CompleteLoopRepairRisk.covered_mass
#print axioms CompleteLoopRepairRisk.evalHist_unbroken
#print axioms CompleteLoopRepairRisk.surv_nonneg
#print axioms CompleteLoopRepairRisk.surv_le
#print axioms CompleteLoopRepairRisk.surv_ge
#print axioms CompleteLoopRepairRisk.surv_le_one
#print axioms CompleteLoopRepairRisk.surv_antitone
#print axioms CompleteLoopRepairRisk.one_sub_surv
#print axioms CompleteLoopRepairRisk.worst_le_iff
#print axioms CompleteLoopRepairRisk.surv_eq_one_iff
#print axioms CompleteLoopRepairRisk.measurableSet_prefix
#print axioms CompleteLoopRepairRisk.state_law
#print axioms CompleteLoopRepairRisk.open_chance
#print axioms CompleteLoopRepairRisk.survival_chance
#print axioms CompleteLoopRepairRisk.survival_forever
#print axioms CompleteLoopRepairRisk.certain_iff
#print axioms CompleteLoopRepairRisk.fails_eventually
#print axioms CompleteLoopRepairRisk.adminCost_disturbed
#print axioms CompleteLoopRepairRisk.adminCost_riskStep
#print axioms CompleteLoopRepairRisk.budget_riskStep
#print axioms CompleteLoopRepairRisk.adminCost_ge
#print axioms CompleteLoopRepairRisk.unbroken_mono
#print axioms CompleteLoopRepairRisk.surv_mono_levy
#print axioms CompleteLoopRepairRisk.cost_le_maintenance
#print axioms CompleteLoopRepairRisk.gov_instPath
#print axioms CompleteLoopRepairRisk.maintenance_eq_instPath
#print axioms CompleteLoopRepairRisk.cap_closed
#print axioms CompleteLoopRepairRisk.unbroken_open
#print axioms CompleteLoopRepairRisk.cap_unbroken
#print axioms CompleteLoopRepairRisk.cap_first_failure
#print axioms CompleteLoopRepairRisk.histProb_nonneg
#print axioms CompleteLoopRepairRisk.histProb_pos_iff
#print axioms CompleteLoopRepairRisk.histProb_sum
#print axioms CompleteLoopRepairRisk.evalHist_smul
#print axioms CompleteLoopRepairRisk.evalHist_point
#print axioms CompleteLoopRepairRisk.histProb_traj
#print axioms CompleteLoopRepairRisk.nodeList_length
#print axioms CompleteLoopRepairRisk.nodeList_child
#print axioms CompleteLoopRepairRisk.par_child
#print axioms CompleteLoopRepairRisk.nodeList_par
#print axioms CompleteLoopRepairRisk.nodeList_injective
#print axioms CompleteLoopRepairRisk.nodeProb_sum
#print axioms CompleteLoopRepairRisk.nodeProb_root
#print axioms CompleteLoopRepairRisk.nodeOpen_child
#print axioms CompleteLoopRepairRisk.nodeKappa_child
#print axioms CompleteLoopRepairRisk.claims_of_closed
#print axioms CompleteLoopRepairRisk.closed_claims
#print axioms CompleteLoopRepairRisk.closed_total
#print axioms CompleteLoopRepairRisk.full_depreciation_NEGATIVE
#print axioms CompleteLoopRepairRisk.nodeProb_weights
#print axioms CompleteLoopRepairRisk.reach_par
#print axioms CompleteLoopRepairRisk.reachTree_par
#print axioms CompleteLoopRepairRisk.reach_weights
#print axioms CompleteLoopRepairRisk.instLinks_iff
#print axioms CompleteLoopRepairRisk.econLinks_of
#print axioms CompleteLoopRepairRisk.riskChain_maintenance
#print axioms CompleteLoopRepairRisk.risk_chain
#print axioms CompleteLoopRepairRisk.recurring_cost_NEGATIVE
#print axioms CompleteLoopRepairRisk.below_mean_can_fail
#print axioms CompleteLoopRepairRisk.mild_ne
#print axioms CompleteLoopRepairRisk.cutLaw_nonneg
#print axioms CompleteLoopRepairRisk.sum_cutLaw
#print axioms CompleteLoopRepairRisk.cutLaw_sum
#print axioms CompleteLoopRepairRisk.cutLaw_support
#print axioms CompleteLoopRepairRisk.mild_disturbed
#print axioms CompleteLoopRepairRisk.mild_ne_surge
#print axioms CompleteLoopRepairRisk.wit_cost
#print axioms CompleteLoopRepairRisk.wit_cut
#print axioms CompleteLoopRepairRisk.wit_mild
#print axioms CompleteLoopRepairRisk.wit_failChance
#print axioms CompleteLoopRepairRisk.witR_plain
#print axioms CompleteLoopRepairRisk.quarter0
#print axioms CompleteLoopRepairRisk.quarter1
#print axioms CompleteLoopRepairRisk.risk_witness
#print axioms CompleteLoopRepairRisk.certain_witness
#print axioms CompleteLoopRepairRisk.reopen_witness
#print axioms CompleteLoopRepairRisk.tree_witness
#print axioms CompleteLoopRepairRisk.reach_witness
#print axioms CompleteLoopRepairRisk.mean_levy_NEGATIVE
