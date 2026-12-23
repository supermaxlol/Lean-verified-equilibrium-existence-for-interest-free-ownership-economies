/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTight

/-!
# Levy rules that people rewrite

DOC
-/

namespace CompleteLoopAmend

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeWitness CrraGeneralSigma

universe w'

/-! ## A procedure that rewrites the rule -/

section Process

variable {St : Type*}

/-- **A procedure for amendments.** After a history, knowing the state of the
institution and the rule in force, it says which rule is in force from now
on. It may keep the old one. How it decides is left open: a vote, an appeal,
a review or an order all fit. -/
abbrev Procedure (St : Type*) := List St → InstitutionalState → LevyRule St → LevyRule St

variable (e : St → Disturbance) (x0 : InstitutionalState) (A : Procedure St) (f0 : LevyRule St)

/-- The state and the rule in force after a history, when the procedure `A`
may rewrite the rule at every date and `f0` is the first rule. -/
def lawAt : List St → InstitutionalState × LevyRule St
  | [] => (x0, A [] x0 f0)
  | s :: h =>
      let x := riskStep x0 (lawAt h).1 ((lawAt h).2 h (lawAt h).1) (e s)
      (x, A (s :: h) x (lawAt h).2)

/-- **The levies that come out of the procedure.** At each history it is the
levy of the rule in force there. -/
def amended : LevyRule St := fun h _ => (lawAt e x0 A f0 h).2 h (lawAt e x0 A f0 h).1

/-- **A procedure is itself a levy rule (PROVED).** The institution goes
through the same states, and the levy at each date is that of the rule then in
force. -/
theorem amended_state : ∀ h : List St,
    stateAt e x0 (amended e x0 A f0) h = (lawAt e x0 A f0 h).1
  | [] => rfl
  | s :: h => by
      show riskStep x0 (stateAt e x0 (amended e x0 A f0) h) _ (e s) = _
      rw [amended_state h]
      rfl

theorem amended_levy (h : List St) : levyAt e x0 (amended e x0 A f0) h
    = (lawAt e x0 A f0 h).2 h (stateAt e x0 (amended e x0 A f0) h) := by
  rw [amended_state]; rfl

variable {e x0 A f0}

/-- Whatever holds of the first rule and is kept by the procedure holds of the
rule in force after every history. -/
theorem law_mem {S : Set (LevyRule St)} (h0 : f0 ∈ S) (hA : ∀ h x, ∀ g ∈ S, A h x g ∈ S) :
    ∀ h, (lawAt e x0 A f0 h).2 ∈ S
  | [] => hA _ _ _ h0
  | _ :: h => hA _ _ _ (law_mem h0 hA h)

end Process

/-! ## What no amendment may break -/

/-- **The two limits.** A levy rule keeps them when it never raises more than
`hi` units, and raises at least two administrations when a failed repair has
closed financing. `c` is what one administration costs. -/
def Keeps {St : Type*} (c hi : ℕ) : Set (LevyRule St) :=
  {g | ∀ h x, g h x ≤ hi ∧ (¬ FinancingOpen x → 2 * c ≤ g h x)}

section Safe

variable {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState} {A : Procedure St}
  {f0 : LevyRule St} {hi : ℕ}

/-- Administration costs the same after any history without a surge. -/
theorem admin_same (hs : ∀ s, e s ≠ Disturbance.costSurge) (f : LevyRule St) :
    ∀ h, adminCost (stateAt e x0 f h) = adminCost x0
  | [] => rfl
  | s :: h => by
      show adminCost (riskStep x0 (stateAt e x0 f h) _ (e s)) = _
      rw [adminCost_riskStep, adminCost_disturbed, ite_eq_right (hs s), admin_same hs f h]

/-- Repair never costs more than two administrations. -/
theorem repair_le (hs : ∀ s, e s ≠ Disturbance.costSurge) (f : LevyRule St) (h : List St) (s : St) :
    repairCost (stateAt e x0 f h) (e s) ≤ 2 * adminCost x0 := by
  unfold repairCost
  rw [adminCost_disturbed, ite_eq_right (hs s), admin_same hs f h]
  omega

/-- **Under rules that keep the limits no two repairs fail in a row (PROVED)**,
however often and by whatever procedure the rule is rewritten. -/
theorem amended_row (hx0 : InstitutionalViability x0) (hs : ∀ s, e s ≠ Disturbance.costSurge)
    (h0 : f0 ∈ Keeps (adminCost x0) hi)
    (hA : ∀ h x, ∀ g ∈ Keeps (adminCost x0) hi, A h x g ∈ Keeps (adminCost x0) hi)
    {P : List St → St → ℝ} {T : ℕ} (n : RHist P T) :
    row (reachTree P T) (fun n => switchAt e x0 (amended e x0 A f0) (nodeList n.1)) n ≤ 1 := by
  classical
  set f := amended e x0 A f0 with hf
  have key : ∀ i n : RHist P T, (reachTree P T).par n = some i →
      ¬ FinancingOpen (stateAt e x0 f (nodeList i.1)) →
      FinancingOpen (stateAt e x0 f (nodeList n.1)) := fun i n hp hc => by
    obtain ⟨s, hs'⟩ := reach_follows.step n i hp
    rw [hs']
    refine (viable_cons_iff hx0 _ s).2.2 ((repair_le hs f _ s).trans ?_)
    have h1 := (law_mem (e := e) (x0 := x0) h0 hA (nodeList i.1) (nodeList i.1) (stateAt e x0 f (nodeList i.1))).2 hc
    exact h1.trans (amended_levy e x0 A f0 _).ge
  rw [row_eq]
  split_ifs with hn
  · exact Nat.zero_le _
  · have hn' : ¬ FinancingOpen (stateAt e x0 f (nodeList n.1)) := fun ho => hn (ite_eq_left ho)
    unfold rowBefore
    rcases hp : (reachTree P T).par n with _ | i
    · exact le_rfl
    · have hi1 : FinancingOpen (stateAt e x0 f (nodeList i.1)) := by
        by_contra hc; exact hn' (key i n hp hc)
      show row _ _ i + 1 ≤ 1
      rw [row_eq, ite_eq_left (show switchAt e x0 f (nodeList i.1) = 1 from ite_eq_left hi1)]

end Safe

/-! ## The loop survives -/

section Loop

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The milestone chain survives any rewriting of the levy rule (PROVED).**
Take the conditions of `VoteBase` and a bound `k`. Then one floor and one top
for capital and one floor for capacity serve every procedure for amendments,
every first rule, every law and every length. On each tree where the levies
that result cost at most `lbar` of output, and where at most `k` repairs fail
in a row, there is an equilibrium with votes and the chain holds at every
node. These two conditions are all that an amendment must leave alone. -/
theorem amended_loop [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hu : 0 ≤ u) (k : ℕ) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (A : Procedure St) (f0 : LevyRule St) (P : List St → St → ℝ) (T : ℕ)
        [Fintype (RHist P T)] [DecidableEq (RHist P T)], InstitutionalViability x0 →
        (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        (∀ n : RHist P T, ((lawAt e x0 A f0 (nodeList n.1)).2 (nodeList n.1)
          (lawAt e x0 A f0 (nodeList n.1)).1 : ℝ) * u ≤ lbar) →
        (∀ n, row (reachTree P T)
          (fun n => switchAt e x0 (amended e x0 A f0) (nodeList n.1)) n ≤ k) →
        ∃ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P D u
            fun _ => c) plain z a ∧
          (∀ n, (∃ c, (reachTree P T).par c = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          ∀ n, FullChainAt (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P
            (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P D u
              fun _ => c) z a n := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := votes_chain_from_primitives.{w'} b hu k
  exact ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 A f0 P T _ _ hx0 hP0 hP1 hl hr =>
    h St e x0 (amended e x0 A f0) P T hx0 hP0 hP1 hl hr⟩

/-- **Any procedure that adopts only rules that keep the two limits
(PROVED).** Nothing else is asked of it. Shocks are any but a surge in
costs. -/
theorem amended_loop_keeps [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hu : 0 ≤ u) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState) (hi : ℕ)
        (A : Procedure St) (f0 : LevyRule St) (P : List St → St → ℝ) (T : ℕ)
        [Fintype (RHist P T)] [DecidableEq (RHist P T)], InstitutionalViability x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        (hi : ℝ) * u ≤ lbar → f0 ∈ Keeps (adminCost x0) hi →
        (∀ h x, ∀ g ∈ Keeps (adminCost x0) hi, A h x g ∈ Keeps (adminCost x0) hi) →
        ∃ z a, VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P D u
            fun _ => c) plain z a ∧
          (∀ n, (∃ c, (reachTree P T).par c = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          ∀ n, FullChainAt (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P
            (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amended e x0 A f0) P D u
              fun _ => c) z a n := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := amended_loop.{w'} b hu 1
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 hi A f0 P T _ _ hx0 hs hP0 hP1 hl h0 hA => ?_⟩
  refine h St e x0 A f0 P T hx0 hP0 hP1 (fun n => ?_) (amended_row hx0 hs h0 hA)
  have h5 := (law_mem (e := e) (x0 := x0) h0 hA (nodeList n.1) (nodeList n.1)
    (lawAt e x0 A f0 (nodeList n.1)).1).1
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h5) hu).trans hl

end Loop

/-! ## A motion at one node -/

section Motion

variable {St : Type*}

open Classical in
/-- **The rule after a motion carries at history `h0`**: `g` from there on, and
`f` everywhere else. Newest shocks come first in a history, so what comes
after `h0` ends in `h0`. -/
noncomputable def amend (f g : LevyRule St) (h0 : List St) : LevyRule St :=
  fun h x => if h0 <:+ h then g h x else f h x

/-- No levy at all. -/
def noLevy : LevyRule St := fun _ _ => 0

variable {e : St → Disturbance} {x0 : InstitutionalState} {f g : LevyRule St} {h0 : List St}

/-- A motion changes no state up to the history at which it carries, and none
on any other branch. -/
theorem amend_state : ∀ {h : List St}, (∀ s h', h = s :: h' → ¬ h0 <:+ h') →
    stateAt e x0 (amend f g h0) h = stateAt e x0 f h
  | [], _ => rfl
  | s :: h, hh => by
      have h1 := hh s h rfl
      have h2 : ∀ s' h', h = s' :: h' → ¬ h0 <:+ h' := fun s' h' he hs =>
        h1 (he ▸ hs.trans (List.suffix_cons s' h'))
      show riskStep x0 (stateAt e x0 (amend f g h0) h) (amend f g h0 h _) (e s) = _
      rw [amend_state h2]
      have : ∀ x, amend f g h0 h x = f h x := fun x => ite_eq_right h1
      rw [this]
      rfl

theorem amend_state_self : stateAt e x0 (amend f g h0) h0 = stateAt e x0 f h0 :=
  amend_state fun s h' he hs => by
    have h1 := hs.length_le
    rw [he] at h1
    simp at h1

/-- **When the levy is ended for good, financing closes for good (PROVED).**
Take a stock below two administrations, which is all that a rule that leaves
nothing over ever holds. After the levy is ended at `h0`, financing is closed
after every later shock, whatever the shocks. -/
theorem noLevy_closes (hx0 : InstitutionalViability x0)
    (hB : (stateAt e x0 f h0).budget < 2 * adminCost (stateAt e x0 f h0)) :
    ∀ h, h0 <:+ h → (stateAt e x0 (amend f noLevy h0) h).budget
        < 2 * adminCost (stateAt e x0 (amend f noLevy h0) h) ∧
      ∀ s, ¬ FinancingOpen (stateAt e x0 (amend f noLevy h0) (s :: h)) := by
  have step : ∀ h, h0 <:+ h → (stateAt e x0 (amend f noLevy h0) h).budget
      < 2 * adminCost (stateAt e x0 (amend f noLevy h0) h) → ∀ s,
      ¬ FinancingOpen (stateAt e x0 (amend f noLevy h0) (s :: h)) ∧
      (stateAt e x0 (amend f noLevy h0) (s :: h)).budget
        < 2 * adminCost (stateAt e x0 (amend f noLevy h0) (s :: h)) := by
    intro h hs hb s
    set x := stateAt e x0 (amend f noLevy h0) h with hx
    have hl : amend f noLevy h0 h x = 0 := ite_eq_left hs
    have hd : (disturbedState x (e s)).budget < 2 * adminCost (disturbedState x (e s)) := by
      rw [budget_disturbed, adminCost_disturbed]
      split_ifs <;> omega
    constructor
    · intro ho
      have h1 := (viable_cons_iff hx0 h s).2.1 ho
      unfold Covered at h1
      rw [← hx, hl] at h1
      unfold repairCost at h1
      omega
    · show (riskStep x0 x _ (e s)).budget < 2 * adminCost (riskStep x0 x _ (e s))
      rw [hl, budget_riskStep, adminCost_riskStep]
      omega
  have key : ∀ h, h0 <:+ h → (stateAt e x0 (amend f noLevy h0) h).budget
      < 2 * adminCost (stateAt e x0 (amend f noLevy h0) h) := by
    intro h
    induction h with
    | nil =>
      intro hs
      obtain rfl := List.suffix_nil.1 hs
      exact hB
    | cons s h ih =>
      intro hs
      rcases List.suffix_cons_iff.1 hs with he | hs'
      · rw [← he, amend_state_self]; exact hB
      · exact (step h hs' (ih hs') s).2
  exact fun h hs => ⟨key h hs, fun s => (step h hs (key h hs) s).1⟩

end Motion

end CompleteLoopAmend
