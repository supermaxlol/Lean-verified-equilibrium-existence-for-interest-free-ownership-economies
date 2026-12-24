/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTight

/-!
# Levy rules that people rewrite

**Status: PROVED.**

The size of the levy has been a rule given from outside. Here people may
replace the rule while the economy runs. A procedure decides at every history
which rule is in force next. It may be any procedure at all, a vote, a
court or a habit, and it may act as often as it likes.

## PROVED

- `amended_state`, `amended_levy`: a rule that is rewritten along the way is
  again a levy rule, so everything proved for one rule applies to it.
- `amended_row`: if every rule adopted keeps the two limits in `Keeps`, no two
  repairs fail in a row. The limits are a largest levy, and enough to cover
  a repair when the books show that one has failed.
- `amended_loop`, `amended_loop_keeps`: from primitives, one floor of capital,
  one top and one floor of capacity serve every such procedure, every law
  of shocks and every length. An equilibrium with votes exists and the
  milestone chain holds at every node.
- `noLevy_closes`, `noLevy_capital`: when the levy ends for good and the stock
  is below two administrations, financing is shut from the next date on, and
  capital falls at least by the factor `1 - δ` a date.
- `cutBack_keeps`, `rewrite_witness`: yearly numbers. The levy is 150, then 200
  after a cut, and after a second cut 100 under the new rule where the old
  one asks 150.

## NEGATIVE

- `end_levy_NEGATIVE`: an amendment that breaks the second limit. No floor of
  capital above zero serves every length any more.

## Limits

- The tree is finite.
- Shocks that raise the running costs of the institution are left out.
- The voting rule, the evidence standard and what an administration costs in
  output are not amended here.
- The procedure is any function. Who would vote for which rule is in
  `CompleteLoopAmendMotion` and `CompleteLoopAmendValue`.
- The other limits are those of `CompleteLoopVoteTreeRange`.
-/

namespace CompleteLoopAmend

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairLedger CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteMarket
  CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTreeWitness CompleteLoopRepairEquilibrium CrraGeneralSigma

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
`hi` units, and raises at least two administrations when the institution's
books show a failed repair, which is a stock below one administration
(`short_iff`). `c` is what one administration costs. -/
def Keeps {St : Type*} (c hi : ℕ) : Set (LevyRule St) :=
  {g | ∀ h x, g h x ≤ hi ∧ (x.budget < adminCost x → 2 * c ≤ g h x)}

section Safe

variable {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState} {A : Procedure St}
  {f0 : LevyRule St} {hi : ℕ}

/-- Administration costs the same after any history that can happen, when a
surge cannot. -/
theorem admin_same {P : List St → St → ℝ}
    (hs : ∀ h s, Reach P (s :: h) → e s ≠ Disturbance.costSurge) (f : LevyRule St) :
    ∀ h, Reach P h → adminCost (stateAt e x0 f h) = adminCost x0
  | [], _ => rfl
  | s :: h, hr => by
      show adminCost (riskStep x0 (stateAt e x0 f h) _ (e s)) = _
      rw [adminCost_riskStep, adminCost_disturbed, ite_eq_right (hs h s hr), admin_same hs f h hr.2]

/-- Repair never costs more than two administrations. -/
theorem repair_le {P : List St → St → ℝ}
    (hs : ∀ h s, Reach P (s :: h) → e s ≠ Disturbance.costSurge) (f : LevyRule St) {h : List St}
    {s : St} (hr : Reach P (s :: h)) :
    repairCost (stateAt e x0 f h) (e s) ≤ 2 * adminCost x0 := by
  unfold repairCost
  rw [adminCost_disturbed, ite_eq_right (hs h s hr), admin_same hs f h hr.2]
  omega

/-- **Under rules that keep the limits no two repairs fail in a row (PROVED)**,
however often and by whatever procedure the rule is rewritten. -/
theorem amended_row (hx0 : InstitutionalViability x0) {P : List St → St → ℝ}
    (hs : ∀ h s, Reach P (s :: h) → e s ≠ Disturbance.costSurge) (h0 : f0 ∈ Keeps (adminCost x0) hi)
    (hA : ∀ h x, ∀ g ∈ Keeps (adminCost x0) hi, A h x g ∈ Keeps (adminCost x0) hi)
    {T : ℕ} (n : RHist P T) :
    row (reachTree P T) (fun n => switchAt e x0 (amended e x0 A f0) (nodeList n.1)) n ≤ 1 := by
  classical
  set f := amended e x0 A f0 with hf
  have key : ∀ i n : RHist P T, (reachTree P T).par n = some i →
      ¬ FinancingOpen (stateAt e x0 f (nodeList i.1)) →
      FinancingOpen (stateAt e x0 f (nodeList n.1)) := fun i n hp hc => by
    obtain ⟨s, hs'⟩ := reach_follows.step n i hp
    have hr := reach_follows.reach n
    rw [hs'] at hr ⊢
    refine (viable_cons_iff hx0 _ s).2.2 ((repair_le hs f hr).trans ?_)
    have h1 := (law_mem (e := e) (x0 := x0) h0 hA (nodeList i.1) (nodeList i.1) (stateAt e x0 f (nodeList i.1))).2
      ((short_iff hx0 _).2 hc)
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
        (∀ h s, Reach P (s :: h) → e s ≠ Disturbance.costSurge) → (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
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

/-- From a node that can be reached, histories of every length go on. -/
theorem reach_on {P : List St → St → ℝ} [Fintype St] (hP1 : ∀ h, ∑ s, P h s = 1)
    (hr : Reach P h0) : ∀ i : ℕ, ∃ t : List St, t.length = i ∧ Reach P (t ++ h0)
  | 0 => ⟨[], rfl, hr⟩
  | i + 1 => by
      obtain ⟨t, h1, h2⟩ := reach_on hP1 hr i
      obtain ⟨s, -, hs⟩ : ∃ s ∈ univ, 0 < P (t ++ h0) s :=
        exists_lt_of_sum_lt (by rw [sum_const_zero, hP1]; exact one_pos)
      exact ⟨s :: t, by rw [List.length_cons, h1], hs, h2⟩

section Tree

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] {D : VData I κ J}
  {u : ℝ} {P : List St → St → ℝ} {T : ℕ} [Fintype (RHist P T)] {cl : RHist P T → ℝ}
  {z : Plan (RHist P T)} {a : I → RHist P T → ℝ}

/-- **Capital wears out once the levy has ended (PROVED).** After the first
date without it, capital at a node is at most the factor `(1 - δ)` a date of
what was carried out at the node where the levy ended. -/
theorem noLevy_capital (hx0 : InstitutionalViability x0) (hx : ∑ j, D.x0 j = 1)
    (hδ : D.P.δ ≤ 1)
    (hB : (stateAt e x0 f h0).budget < 2 * adminCost (stateAt e x0 f h0))
    (hv : VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u cl)
      plain z a) {m : RHist P T} (hm : nodeList m.1 = h0) :
    ∀ (t : List St) (s : St) (n : RHist P T), nodeList n.1 = s :: (t ++ h0) →
      kN (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u cl) plain z n
        ≤ (1 - D.P.δ) ^ t.length * z m 0 := by
  have par : ∀ {n : RHist P T} {s : St} {h : List St}, nodeList n.1 = s :: h →
      ∃ i, (reachTree P T).par n = some i ∧ nodeList i.1 = h := fun {n s h} hn => by
    rcases hp : (reachTree P T).par n with _ | i
    · have := reach_follows.root n hp
      rw [this] at hn
      exact absurd hn (by simp)
    · obtain ⟨s', hs'⟩ := reach_follows.step n i hp
      rw [hs'] at hn
      exact ⟨i, rfl, (List.cons.inj hn).2⟩
  have hk : ∀ {n i : RHist P T}, (reachTree P T).par n = some i →
      kN (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u cl) plain z n
        = z i 0 := fun {n i} hp => by
    unfold kN
    rw [show (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u
      cl).tr.par n = some i from hp]
    rfl
  intro t
  induction t with
  | nil =>
    intro s n hn
    obtain ⟨i, hi, hl⟩ := par hn
    obtain rfl : i = m := Subtype.ext (nodeList_injective (hl.trans hm.symm))
    rw [hk hi, List.length_nil, pow_zero, one_mul]
  | cons s' t ih =>
    intro s n hn
    obtain ⟨i, hi, hl⟩ := par hn
    rw [hk hi]
    have h1 := ih s' i hl
    have h2 : (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u
        cl).kap i = 0 := by
      refine ite_eq_right ?_
      show ¬ FinancingOpen (stateAt e x0 (amend f noLevy h0) (nodeList i.1))
      rw [hl]
      exact (noLevy_closes hx0 hB _ (List.suffix_append t h0)).2 s'
    refine ((closed_wears hx hv h2).2).trans ?_
    rw [List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hδ)

end Tree

/-- **NEGATIVE: an amendment that breaks the limit on closures.** End the levy
for good at a history that can happen, with a stock below two administrations.
Then for every floor `m0 > 0` and every top `M` there is a length from which
on no vote equilibrium keeps capital between them. So the one floor of
`amended_loop` that serves every length is lost. All the other
conditions of that theorem may hold. -/
theorem end_levy_NEGATIVE {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
    [Fintype St] {D : VData I κ J} (hx0 : InstitutionalViability x0) (hx : ∑ j, D.x0 j = 1)
    (hδ0 : 0 < D.P.δ) (hδ : D.P.δ ≤ 1)
    (hB : (stateAt e x0 f h0).budget < 2 * adminCost (stateAt e x0 f h0)) {P : List St → St → ℝ}
    (hP1 : ∀ h, ∑ s, P h s = 1) (hr : Reach P h0) (u : ℝ) {m0 : ℝ} (hm0 : 0 < m0) (M : ℝ) :
    ∃ N, ∀ (T : ℕ) [Fintype (RHist P T)], N ≤ T → ∀ (cl : RHist P T → ℝ) (z : Plan (RHist P T))
      (a : I → RHist P T → ℝ),
      VoteEq (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u cl)
        plain z a →
      ¬ ∀ n, (∃ c, (reachTree P T).par c = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M := by
  have hq0 : 0 ≤ 1 - D.P.δ := sub_nonneg.2 hδ
  have ht : Tendsto (fun i : ℕ => (1 - D.P.δ) ^ i * M) atTop (𝓝 (0 * M)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 (by linarith)).mul_const M
  rw [zero_mul] at ht
  obtain ⟨i, hi⟩ := (ht.eventually_lt_const hm0).exists
  obtain ⟨t, hl, hrt⟩ := reach_on hP1 hr (i + 2)
  refine ⟨(t ++ h0).length, fun T _ hT cl z a hv hall => ?_⟩
  obtain ⟨s2, t2, rfl⟩ : ∃ s t', t = s :: t' := List.exists_cons_of_length_eq_add_one hl
  obtain ⟨s1, t1, rfl⟩ : ∃ s t', t2 = s :: t' :=
    List.exists_cons_of_length_eq_add_one (n := i) (by simpa using hl)
  have hl1 : t1.length = i := by simpa using hl
  obtain ⟨n2, hn2⟩ := node_exists (P := P) (T := T) _ hrt hT
  obtain ⟨n1, hn1⟩ := node_exists (P := P) (T := T) _ hrt.2 ((Nat.le_succ _).trans hT)
  have hr0 : Reach P h0 := hr
  obtain ⟨m, hm⟩ := node_exists (P := P) (T := T) h0 hr0
    (le_trans (by simp [List.length_append]; omega) hT)
  obtain ⟨n0, hn0⟩ : ∃ n : RHist P T, ∃ s, (reachTree P T).par n = some m ∧ s = s := by
    obtain ⟨t', h1, h2⟩ := reach_on hP1 hr 1
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) _ h2
      (le_trans (by simp [List.length_append]; omega) hT)
    exact ⟨n, s, par_of_cons (hn.trans (by rw [hm]; rfl)), rfl⟩
  have h3 := noLevy_capital hx0 hx hδ hB hv hm t1 s1 n1 hn1
  have h4 := (hall m ⟨n0, hn0.choose_spec.1⟩).2
  have h5 := hall n1 ⟨n2, par_of_cons (hn2.trans (by rw [hn1]; rfl))⟩
  have h6 : (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u
      cl).kap n1 = 0 := by
    refine ite_eq_right ?_
    show ¬ FinancingOpen (stateAt e x0 (amend f noLevy h0) (nodeList n1.1))
    rw [hn1]
    exact (noLevy_closes hx0 hB _ (List.suffix_append t1 h0)).2 s1
  have h7 := (closed_wears hx hv h6).2
  rw [hl1] at h3
  have h8 := mul_le_mul_of_nonneg_left h4 (pow_nonneg hq0 i)
  have h9 : 0 ≤ kN (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u
      cl) plain z n1 := by
    obtain ⟨i', hi', -⟩ : ∃ i', (reachTree P T).par n1 = some i' ∧ True := by
      rcases hq : (reachTree P T).par n1 with _ | i'
      · have := reach_follows.root n1 hq
        rw [this] at hn1
        exact absurd hn1 (by simp)
      · exact ⟨i', rfl, trivial⟩
    have e1 : kN (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u cl)
        plain z n1 = z i' 0 := by
      unfold kN
      rw [show (voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (amend f noLevy h0) P D u
        cl).tr.par n1 = some i' from hi']
      rfl
    rw [e1, hv.clear i']
    exact sum_nonneg fun j _ => ((hv.best j).1 i').1
  have h10 := mul_le_mul_of_nonneg_right (sub_le_self 1 hδ0.le) h9
  have h11 := h5.1
  have h12 := h7.trans h10
  linarith

end Motion

/-! ## Witness -/

/-- **A procedure that learns.** It keeps the rule while the books are in order.
After a failed repair it adopts the rule that leaves nothing over. -/
def cutBack : Procedure Disturbance := fun _ x g =>
  if x.budget < adminCost x then raiseRule 100 200 else g

/-- Both rules keep the two limits, and so does the procedure. -/
theorem cutBack_keeps : (raiseRule 150 200 : LevyRule Disturbance) ∈
      Keeps (adminCost canonicalInstitutionalState) 200 ∧
    ∀ h x, ∀ g ∈ Keeps (adminCost canonicalInstitutionalState) 200,
      cutBack h x g ∈ Keeps (adminCost canonicalInstitutionalState) 200 := by
  have hc : adminCost canonicalInstitutionalState = 100 := by decide
  have key : ∀ lo ≤ 200, (raiseRule lo 200 : LevyRule Disturbance) ∈
      Keeps (adminCost canonicalInstitutionalState) 200 := fun lo hlo h x => by
    rw [hc]
    unfold raiseRule
    split_ifs with hx
    · exact ⟨le_rfl, fun _ => le_rfl⟩
    · exact ⟨hlo, fun h1 => absurd h1 hx⟩
  refine ⟨key 150 (by norm_num), fun h x g hg => ?_⟩
  unfold cutBack
  split_ifs
  · exact key 100 (by norm_num)
  · exact hg

/-- **Witness: a rule rewritten in the middle of the game.** The yearly economy
of `CompleteLoopVoteTreeWitness`. The levy starts at 150, a cut closes
financing, and the procedure then adopts the rule that leaves nothing over.
On every tree of two dates or more there is an equilibrium with votes, and the
chain holds at every node. The levies are 150 at the start and 200 after the
cut. After a second cut, which is covered, the levy is 100, where the first
rule would still ask 150. -/
theorem rewrite_witness :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ 64 ∧ 64 ≤ M ∧ 0 < c ∧ ∀ (T : ℕ), 2 ≤ T →
      ∀ [Fintype (RHist (cutLaw (1 / 4)) T)] [DecidableEq (RHist (cutLaw (1 / 4)) T)],
      (∃ z a, VoteEq (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (amended id canonicalInstitutionalState cutBack
            (raiseRule 150 200)) (cutLaw (1 / 4)) yearD (1 / 10000) fun _ => c) plain z a ∧
        (∀ n, (∃ k, (reachTree (cutLaw (1 / 4)) T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∀ n, FullChainAt (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
          canonicalInstitutionalState (amended id canonicalInstitutionalState cutBack
            (raiseRule 150 200)) (cutLaw (1 / 4))
          (voteOn (reachTree (cutLaw (1 / 4)) T) (fun n => nodeList n.1) id
            canonicalInstitutionalState (amended id canonicalInstitutionalState cutBack
              (raiseRule 150 200)) (cutLaw (1 / 4)) yearD (1 / 10000) fun _ => c) z a n) ∧
      ∃ o d1 d2 : RHist (cutLaw (1 / 4)) T, nodeList o.1 = [] ∧
        nodeList d1.1 = [Disturbance.budgetCut] ∧
        nodeList d2.1 = [Disturbance.budgetCut, Disturbance.budgetCut] ∧
        levyAt id canonicalInstitutionalState (amended id canonicalInstitutionalState cutBack
          (raiseRule 150 200)) (nodeList o.1) = 150 ∧
        levyAt id canonicalInstitutionalState (amended id canonicalInstitutionalState cutBack
          (raiseRule 150 200)) (nodeList d1.1) = 200 ∧
        levyAt id canonicalInstitutionalState (amended id canonicalInstitutionalState cutBack
          (raiseRule 150 200)) (nodeList d2.1) = 100 ∧
        levyAt id canonicalInstitutionalState (raiseRule 150 200) (nodeList d2.1) = 150 := by
  have hv := canonical_institutional_viability
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := amended_loop_keeps yearD_base (u := 1 / 10000)
    (by norm_num)
  have hK : (yearD.P).K0 = 64 := year_num.2
  rw [hK] at h2 h3
  refine ⟨m0, M, c, h1, h2, h3, h4, fun T hT _ _ => ⟨?_, ?_⟩⟩
  · refine h Disturbance id canonicalInstitutionalState 200 cutBack (raiseRule 150 200)
      (cutLaw (1 / 4)) T hv (fun h s hr => ?_) (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _)
      (by norm_num) cutBack_keeps.1 cutBack_keeps.2
    rcases cutLaw_support hr.1 with rfl | rfl
    · decide
    · exact mild_ne_surge h
  · obtain ⟨o, ho⟩ := node_exists (P := cutLaw (1 / 4)) (T := T) _ (wit_reach_cut 0)
      (Nat.zero_le _)
    obtain ⟨c, hc⟩ := node_exists (P := cutLaw (1 / 4)) (T := T) _ (wit_reach_cut 1)
      ((by simp : (List.replicate 1 Disturbance.budgetCut).length ≤ 2).trans hT)
    obtain ⟨d, hd⟩ := node_exists (P := cutLaw (1 / 4)) (T := T) _ (wit_reach_cut 2)
      (by simpa using hT)
    refine ⟨o, c, d, ho, hc, hd, ?_, ?_, ?_, ?_⟩
    · rw [ho]; decide
    · rw [hc]; decide
    · rw [hd]; decide
    · rw [hd]; decide

end CompleteLoopAmend

#print axioms CompleteLoopAmend.amended_state
#print axioms CompleteLoopAmend.amended_levy
#print axioms CompleteLoopAmend.law_mem
#print axioms CompleteLoopAmend.admin_same
#print axioms CompleteLoopAmend.repair_le
#print axioms CompleteLoopAmend.amended_row
#print axioms CompleteLoopAmend.amended_loop
#print axioms CompleteLoopAmend.amended_loop_keeps
#print axioms CompleteLoopAmend.amend_state
#print axioms CompleteLoopAmend.amend_state_self
#print axioms CompleteLoopAmend.noLevy_closes
#print axioms CompleteLoopAmend.reach_on
#print axioms CompleteLoopAmend.noLevy_capital
#print axioms CompleteLoopAmend.end_levy_NEGATIVE
#print axioms CompleteLoopAmend.cutBack_keeps
#print axioms CompleteLoopAmend.rewrite_witness
