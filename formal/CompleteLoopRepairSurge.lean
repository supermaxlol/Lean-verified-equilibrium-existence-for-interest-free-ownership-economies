/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteNode

/-!
# Surges in the cost of administration that last

**Status: PROVED.**

`CompleteLoopRepairLedger` and `CompleteLoopVoteTight` leave one shock out: a
surge in costs. A surge doubles what administration costs, and the cost does
not come back down (`Disturbance.costSurge`, Stage 1862). The tight levy reads
the first cost, so after a surge it is too low. This file closes that gap for
surges that are bounded in number.

## The levy

`refill R` reads the cost in force. It pays this date's administration and
brings the stock back to one more administration and a reserve of `R`. With
`R = 0` and no surges it is the tight levy (`refill_tight`).

## Results

- `cost_surges` (**PROVED**): after `k` surges administration costs `2 ^ k` times
  what it did, under any levy.
- `refill_stock`, `refill_zero` (**PROVED**): after every history of any shocks the
  stock is at most one administration at the cost in force and the reserve, and
  administration is paid in full. With no reserve the stock is one
  administration or nothing.
- `refill_row` (**PROVED**): failures in a row are at most the surges on the history
  and one more.
- `votes_surge` (**PROVED**): existence from primitives on every finite tree of
  shocks on which costs surge at most `N` times on any history. The highest levy
  has to stay within `lbar` of output. Households vote on who pays and on
  compute capacity. The milestone chain holds at every node, and every use of
  output is named.

## Witness and NEGATIVE

- `surge_witness`: yearly numbers. A cut and then a surge close financing twice
  in a row. The next quiet date opens it at the doubled cost.
- `endless_surge_NEGATIVE`, `all_output_NEGATIVE`: drop the bound on the number of
  surges. If they never stop, no levy rule at all keeps financing open, even one
  that may take all of output.

## Remaining gaps

- **The bound on surges is needed, and it cannot hold on the tree with no last
  date.** There every shock has a chance after every history. Surges that pass
  are the case for that tree. They are in `CompleteLoopRepairReserve`.
- **A surge always closes financing for one date** when there is no reserve.
- **The levy's size is a rule, not a vote**, and so is the reserve.
- The other limits are those of `CompleteLoopVoteTight`.
-/

namespace CompleteLoopRepairSurge

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree CompleteLoopRepairLedger
  CompleteLoopNodeRange CompleteLoopVoteTree CompleteLoopVoteTreeChain CompleteLoopVoteTreeRange
  CompleteLoopVoteTight

universe w'

section Rule

variable {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState}

/-- **The levy that refills the stock.** It pays this date's administration at
the cost in force, and brings the stock back to one more administration and a
reserve of `R`. -/
def refill (R : ℕ) : LevyRule St := fun _ x => 2 * adminCost x + R - x.budget

/-- Surges in costs along a history. -/
def surgesIn (e : St → Disturbance) : List St → ℕ
  | [] => 0
  | s :: h => surgesIn e h + if e s = Disturbance.costSurge then 1 else 0

theorem surges_cons (s : St) (h : List St) :
    surgesIn e (s :: h) = surgesIn e h + if e s = Disturbance.costSurge then 1 else 0 := rfl

/-- **Every surge doubles the cost of administration (PROVED)**, under any levy. -/
theorem cost_surges (f : LevyRule St) (h : List St) :
    adminCost (stateAt e x0 f h) = 2 ^ surgesIn e h * adminCost x0 := by
  induction h with
  | nil => simp [stateAt, surgesIn]
  | cons s h ih =>
    show adminCost (riskStep _ _ _ _) = _
    rw [adminCost_riskStep, adminCost_disturbed, ih, surges_cons]
    split_ifs
    · rw [pow_succ]; ring
    · rw [add_zero]

/-- Financing is open exactly when the stock holds the next date's administration. -/
theorem open_iff (hx0 : InstitutionalViability x0) (f : LevyRule St) (h : List St) :
    FinancingOpen (stateAt e x0 f h) ↔
      adminCost (stateAt e x0 f h) ≤ (stateAt e x0 f h).budget := by
  rw [← not_iff_not, not_le]; exact (short_iff hx0 h).symm

/-- **What the refilling levy does with any shocks (PROVED).** After every
history the stock is at most one administration at the cost in force and the
reserve. After a failure it is at most the reserve. The next date's
administration is always paid in full. After a failure the next repair works
unless costs surge again. -/
theorem refill_stock (hx0 : InstitutionalViability x0) {R : ℕ}
    (hb : x0.budget ≤ adminCost x0 + R) (h : List St) :
    (stateAt e x0 (refill R) h).budget ≤ adminCost (stateAt e x0 (refill R) h) + R ∧
    (¬ FinancingOpen (stateAt e x0 (refill R) h) → (stateAt e x0 (refill R) h).budget ≤ R) ∧
    (∀ s, paidAdmin (stateAt e x0 (refill R) h) (levyAt e x0 (refill R) h) (e s)
      = adminCost (disturbedState (stateAt e x0 (refill R) h) (e s))) ∧
    ∀ s, ¬ FinancingOpen (stateAt e x0 (refill R) h) → e s ≠ Disturbance.costSurge →
      FinancingOpen (stateAt e x0 (refill R) (s :: h)) := by
  have key : (stateAt e x0 (refill R) h).budget ≤ adminCost (stateAt e x0 (refill R) h) + R ∧
      (¬ FinancingOpen (stateAt e x0 (refill R) h) →
        (stateAt e x0 (refill R) h).budget ≤ R) := by
    induction h with
    | nil => exact ⟨hb, fun hc => absurd (viable_open hx0) hc⟩
    | cons s h ih =>
      obtain ⟨i1, i2⟩ := ih
      rw [open_iff hx0] at i2 ⊢
      simp only [stateAt]
      rw [adminCost_riskStep, budget_riskStep, adminCost_disturbed, budget_disturbed]
      unfold refill
      by_cases h1 : e s = Disturbance.costSurge
      · have h2 : e s ≠ Disturbance.budgetCut := by rw [h1]; decide
        rw [ite_eq_left h1, ite_eq_right h2]
        unfold refill at i1 i2
        omega
      · rw [ite_eq_right h1]
        unfold refill at i1 i2
        split_ifs <;> omega
  refine ⟨key.1, key.2, fun s => ?_, fun s hc hs => ?_⟩
  · unfold paidAdmin levyAt refill
    rw [adminCost_disturbed, budget_disturbed]
    have := key.1
    unfold refill at this
    by_cases h1 : e s = Disturbance.costSurge
    · have h2 : e s ≠ Disturbance.budgetCut := by rw [h1]; decide
      rw [ite_eq_left h1, ite_eq_right h2]; omega
    · rw [ite_eq_right h1]; split_ifs <;> omega
  · have h1 := key.2 hc
    rw [open_iff hx0]
    simp only [stateAt]
    rw [adminCost_riskStep, budget_riskStep, adminCost_disturbed, budget_disturbed,
      ite_eq_right hs]
    unfold refill at h1 ⊢
    split_ifs <;> omega

/-- **With no reserve the stock is exactly one administration or nothing
(PROVED)**, whatever the shocks, surges included. -/
theorem refill_zero (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0)
    (h : List St) :
    (FinancingOpen (stateAt e x0 (refill 0) h) →
      (stateAt e x0 (refill 0) h).budget = adminCost (stateAt e x0 (refill 0) h)) ∧
    (¬ FinancingOpen (stateAt e x0 (refill 0) h) → (stateAt e x0 (refill 0) h).budget = 0) := by
  obtain ⟨h1, h2, -, -⟩ := refill_stock (e := e) hx0 (R := 0) (by simpa using hb) h
  exact ⟨fun ho => le_antisymm (by simpa using h1) ((open_iff hx0 _ h).1 ho),
    fun hc => Nat.le_zero.1 (h2 hc)⟩

/-- **Without surges it is the tight levy (PROVED).** The two rules give the
same states and the same levies at every history. -/
theorem refill_tight (hx0 : InstitutionalViability x0) (hb : x0.budget ≤ adminCost x0)
    (hs : ∀ s, e s ≠ Disturbance.costSurge) (h : List St) :
    stateAt e x0 (refill 0) h = stateAt e x0 (tightRule x0) h ∧
      levyAt e x0 (refill 0) h = levyAt e x0 (tightRule x0) h := by
  have key : ∀ h : List St, refill 0 h (stateAt e x0 (tightRule x0) h)
      = tightRule x0 h (stateAt e x0 (tightRule x0) h) := fun h => by
    obtain ⟨h1, h2, h3, -⟩ := tight_stock hx0 hb hs h
    obtain ⟨h4, h5⟩ := raise_levy (e := e) hx0 (adminCost x0) (2 * adminCost x0) h
    unfold refill
    by_cases ho : FinancingOpen (stateAt e x0 (tightRule x0) h)
    · rw [h1, h2 ho]; refine Eq.trans ?_ (h4 ho).symm; omega
    · rw [h1, h3 ho]; refine Eq.trans ?_ (h5 ho).symm; omega
  have hst : stateAt e x0 (refill 0) h = stateAt e x0 (tightRule x0) h := by
    induction h with
    | nil => rfl
    | cons s h ih => simp only [stateAt]; rw [ih, key]
  exact ⟨hst, by unfold levyAt; rw [hst, key]⟩

/-- The refilling levy is at most two administrations at the cost in force, and
the reserve. -/
theorem refill_le {R n : ℕ} {h : List St} (hn : surgesIn e h ≤ n) :
    levyAt e x0 (refill R) h ≤ 2 ^ (n + 1) * adminCost x0 + R := by
  have h1 := cost_surges (e := e) (x0 := x0) (refill R) h
  have h2 := Nat.mul_le_mul_right (adminCost x0) (Nat.pow_le_pow_right two_pos hn)
  unfold levyAt
  show 2 * adminCost _ + R - _ ≤ _
  rw [h1, pow_succ, mul_right_comm]
  omega

/-- **Failures in a row are at most the surges and one more (PROVED)**, on any
tree of histories. -/
theorem refill_row {Nd : Type*} {tr : CompleteLoopTree.Tree Nd} {hl : Nd → List St}
    {P : List St → St → ℝ} (hf : Follows tr hl P) (hx0 : InstitutionalViability x0) {R : ℕ}
    (hb : x0.budget ≤ adminCost x0 + R) (n : Nd) :
    row tr (fun n => switchAt e x0 (refill R) (hl n)) n ≤ surgesIn e (hl n) + 1 := by
  refine Tree.induction tr
    (fun n => row tr (fun n => switchAt e x0 (refill R) (hl n)) n ≤ surgesIn e (hl n) + 1)
    (fun n hn => ?_) (fun n i hni ih => ?_) n
  · rw [row_eq]; unfold rowBefore; rw [hn]; simp only; split_ifs <;> omega
  · obtain ⟨s, hs⟩ := hf.step n i hni
    rw [row_eq]
    unfold rowBefore
    rw [hni]
    split_ifs with h1
    · omega
    have hc : ¬ FinancingOpen (stateAt e x0 (refill R) (s :: hl i)) := fun ho =>
      h1 (by show switchAt e x0 (refill R) (hl n) = 1; rw [hs]; exact ite_eq_left ho)
    by_cases ho : FinancingOpen (stateAt e x0 (refill R) (hl i))
    · have h2 : row tr (fun n => switchAt e x0 (refill R) (hl n)) i = 0 := by
        rw [row_eq]; exact ite_eq_left (ite_eq_left ho)
      simp only [h2]; omega
    · have h3 : e s = Disturbance.costSurge := by
        by_contra h3
        exact hc ((refill_stock hx0 hb (hl i)).2.2.2 s ho h3)
      rw [hs, surges_cons, ite_eq_left h3]
      simp only at ih ⊢
      omega

/-- **NEGATIVE: no levy survives surges that never stop.** Take any levy rule at
all that never sets more than `L`. If costs surge at every date, there is a date
from which financing is closed for good. -/
theorem endless_surge_NEGATIVE (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    {f : LevyRule St} {L : ℕ} (hL : ∀ h, levyAt e x0 f h ≤ L) {s : St}
    (hs : e s = Disturbance.costSurge) :
    ∃ k0, ∀ k, k0 ≤ k → ¬ FinancingOpen (stateAt e x0 f (List.replicate k s)) := by
  have h1 : ∀ k, surgesIn e (List.replicate k s) = k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ]; rw [surges_cons, ih, ite_eq_left hs]
  have h2 : ∀ k, (stateAt e x0 f (List.replicate k s)).budget ≤ x0.budget + k * L := fun k => by
    induction k with
    | zero => simp [stateAt]
    | succ k ih =>
      rw [List.replicate_succ]
      simp only [stateAt]
      rw [budget_riskStep, budget_disturbed]
      have h3 := hL (List.replicate k s)
      unfold levyAt at h3
      rw [add_mul]
      split_ifs <;> omega
  refine ⟨2 * (x0.budget + 2 * L + 1), fun k hk ho => ?_⟩
  have h3 := (open_iff hx0 f _).1 ho
  rw [cost_surges, h1] at h3
  have h4 := h3.trans (h2 k)
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 2 ∧ k = 2 * j + r :=
    ⟨k / 2, k % 2, Nat.mod_lt _ two_pos, (Nat.div_add_mod k 2).symm⟩
  have hj : x0.budget + 2 * L + 1 ≤ j := by omega
  have h5 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h6 : 2 ^ j * 2 ^ j ≤ 2 ^ (2 * j + r) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have h7 : 2 ^ (2 * j + r) ≤ 2 ^ (2 * j + r) * adminCost x0 := Nat.le_mul_of_pos_right _ ha
  have h8 := Nat.mul_le_mul h5 h5
  have h9 : (2 * j + r) * L ≤ (2 * j + 1) * L := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **NEGATIVE, in output.** A unit of levy costs the share `u > 0` of output.
Even a rule that may take all of output fails for good when surges never
stop. -/
theorem all_output_NEGATIVE (hx0 : InstitutionalViability x0) (ha : 0 < adminCost x0)
    {f : LevyRule St} {u : ℝ} (hu : 0 < u) (hL : ∀ h, (levyAt e x0 f h : ℝ) * u ≤ 1) {s : St}
    (hs : e s = Disturbance.costSurge) :
    ∃ k0, ∀ k, k0 ≤ k → ¬ FinancingOpen (stateAt e x0 f (List.replicate k s)) :=
  endless_surge_NEGATIVE hx0 ha (L := ⌊1 / u⌋₊)
    (fun h => Nat.le_floor ((le_div_iff₀ hu).2 (hL h))) hs

end Rule

/-! ## Votes with surges in costs -/

section Main

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The voting economy with the refilling levy, and no levy at the last date. -/
noncomputable abbrev refillV {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (T R : ℕ) (D : VData I κ J) (u c : ℝ) : VTree (RHist P T) I κ J :=
  voteOn (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T (refill R)) P D u fun _ => c

/-- **The chain with votes and surges in costs, with every use of output
named.** The cost in force is the state's own `adminCost`. -/
structure SurgeVotes {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState)
    (P : List St → St → ℝ) (T R : ℕ) [Fintype (RHist P T)] (D : VData I κ J) (u c : ℝ)
    (z : Plan (RHist P T)) (a : I → RHist P T → ℝ) : Prop where
  /-- Best plans against the risk, claims that add up, and no ballot beaten. -/
  eq : VoteEq (refillV e x0 P T R D u c) plain z a
  /-- The milestone chain at every node. -/
  chain : ∀ n, FullChainAt (reachTree P T) (fun n => nodeList n.1) e x0 (lastFree T (refill R))
    P (refillV e x0 P T R D u c) z a n
  /-- The institution's stock is at most one administration at the cost in force
  and the reserve. After a failure it is at most the reserve. -/
  stock : ∀ n : RHist P T,
    (stateAt e x0 (lastFree T (refill R)) (nodeList n.1)).budget
      ≤ adminCost (stateAt e x0 (lastFree T (refill R)) (nodeList n.1)) + R ∧
    (¬ FinancingOpen (stateAt e x0 (lastFree T (refill R)) (nodeList n.1)) →
      (stateAt e x0 (lastFree T (refill R)) (nodeList n.1)).budget ≤ R)
  /-- Each surge so far has doubled the cost in force. -/
  cost : ∀ n : RHist P T, adminCost (stateAt e x0 (lastFree T (refill R)) (nodeList n.1))
    = 2 ^ surgesIn e (nodeList n.1) * adminCost x0
  /-- Settlement with every use named, for every node and whichever comes next.
  Administration is paid in full. -/
  split : ∀ m n, (reachTree P T).par n = some m →
    VoteSplit (fun n : RHist P T => nodeList n.1) e x0 (lastFree T (refill R)) u
      (refillV e x0 P T R D u c) z a m n ∧
    ∀ s, paidAdmin (stateAt e x0 (lastFree T (refill R)) (nodeList m.1))
        (levyAt e x0 (lastFree T (refill R)) (nodeList m.1)) (e s)
      = adminCost (disturbedState (stateAt e x0 (lastFree T (refill R)) (nodeList m.1)) (e s))
  /-- Every node has a next one or settles as a last date. -/
  last : ∀ m, (∃ n, (reachTree P T).par n = some m) ∨ LastAt (refillV e x0 P T R D u c) z a m

/-- **Votes on every finite tree of shocks, surges in costs included (PROVED).**
Take the conditions of `VoteBase` and any number `N`. On every history costs
surge at most `N` times, and each surge doubles the cost of administration for
good. The levy refills the stock at the cost in force. It has to stay within
`lbar` of output at the highest cost that can come. Then one floor and one top
for capital and one floor for capacity serve every such law and every length.
On each tree there is an equilibrium with votes, the milestone chain holds at
every node, and goods balance with nothing left over. -/
theorem votes_surge [Nonempty I] {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar)
    (hu : 0 ≤ u) (N : ℕ) :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (P : List St → St → ℝ) (T R : ℕ) [Fintype (RHist P T)] [DecidableEq (RHist P T)],
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 + R →
        (∀ h, Reach P h → h.length ≤ T → surgesIn e h ≤ N) →
        (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) →
        ((2 ^ (N + 1) * adminCost x0 + R : ℕ) : ℝ) * u ≤ lbar →
        ∃ z a, SurgeVotes e x0 P T R D u c z a ∧
          (∀ n, (∃ k, (reachTree P T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
          ∀ n, row (reachTree P T)
            (fun n => switchAt e x0 (lastFree T (refill R)) (nodeList n.1)) n
              ≤ surgesIn e (nodeList n.1) + 1 := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := votes_chain_from_primitives.{w'} b hu (N + 1)
  refine ⟨m0, M, c, h1, h2, h3, h4, fun St _ e x0 P T R _ _ hx0 hb hN hP0 hP1 hl => ?_⟩
  have hsw : (fun n : RHist P T => switchAt e x0 (lastFree T (refill R)) (nodeList n.1))
      = fun n => switchAt e x0 (refill R) (nodeList n.1) := by
    funext n
    unfold switchAt
    rw [state_lastFree _ (len_le n)]
  have hrow : ∀ n, row (reachTree P T)
      (fun n => switchAt e x0 (lastFree T (refill R)) (nodeList n.1)) n
        ≤ surgesIn e (nodeList n.1) + 1 := fun n => by
    rw [hsw]; exact refill_row reach_follows hx0 hb n
  have hlev : ∀ n : RHist P T,
      (levyAt e x0 (lastFree T (refill R)) (nodeList n.1) : ℝ) * u ≤ lbar := fun n => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hu) hl
    have h5 : levyAt e x0 (lastFree T (refill R)) (nodeList n.1)
        ≤ 2 ^ (N + 1) * adminCost x0 + R := by
      rcases (len_le n).lt_or_eq with hlt | heq
      · rw [levy_lastFree hlt]; exact refill_le (hN _ n.2 (len_le n))
      · rw [levy_last heq]; exact Nat.zero_le _
    exact_mod_cast h5
  obtain ⟨z, a, e1, e2, e3⟩ := h St e x0 (lastFree T (refill R)) P T hx0 hP0 hP1 hlev
    fun n => (hrow n).trans (Nat.succ_le_succ (hN _ n.2 (len_le n)))
  refine ⟨z, a, ⟨e1, e3, fun n => ?_, fun n => cost_surges _ _, fun m n hp =>
    ⟨vote_split reach_follows hp (e3 m).1, fun s => ?_⟩, fun m => ?_⟩, e2, hrow⟩
  · rw [state_lastFree _ (len_le n)]
    have h5 := refill_stock (e := e) hx0 hb (nodeList n.1)
    exact ⟨h5.1, h5.2.1⟩
  · have hlt : (nodeList m.1).length < T := by
      obtain ⟨s', hs'⟩ := reach_follows.step n m hp
      have h5 : nodeList n.1 = s' :: nodeList m.1 := hs'
      have h6 := len_le n
      rw [h5] at h6; exact h6
    rw [levy_lastFree hlt, state_lastFree _ hlt.le]
    exact (refill_stock hx0 hb _).2.2.1 s
  · by_cases hm : ∃ n, (reachTree P T).par n = some m
    · exact .inl hm
    · refine .inr (vote_last b.σ_gt_one (fun j n => mul_pos (pow_pos (b.reg.β_pos j) _)
        ((histProb_pos_iff hP0 _).2 n.2)) e1 (e3 m).1 (fun n hn => hm ⟨n, hn⟩) ?_)
      have hT : (nodeList m.1).length = T := by
        refine le_antisymm (len_le m) (not_lt.1 fun hlt => hm ?_)
        obtain ⟨s, -, h5⟩ : ∃ s ∈ univ, 0 < P (nodeList m.1) s :=
          exists_lt_of_sum_lt (by rw [sum_const_zero, hP1]; exact one_pos)
        obtain ⟨n, hn⟩ := node_exists (P := P) (T := T) (s :: nodeList m.1) ⟨h5, m.2⟩ hlt
        exact ⟨n, par_of_cons hn⟩
      show (levyAt e x0 (lastFree T (refill R)) (nodeList m.1) : ℝ) * u = 0
      rw [levy_last hT, Nat.cast_zero, zero_mul]

end Main

/-! ## Witness at yearly numbers -/

section Witness

open CompleteLoopVoteTreeWitness

/-- A quiet date, a budget cut, a surge in costs. -/
def three : Fin 3 → Disturbance := ![.none, .budgetCut, .costSurge]

/-- Costs surge at most once. Until then a surge and a cut have chance `1/8`
each. After it a cut has chance `1/4`. -/
noncomputable def onceP (h : List (Fin 3)) : Fin 3 → ℝ :=
  if surgesIn three h = 0 then ![3 / 4, 1 / 8, 1 / 8] else ![3 / 4, 1 / 4, 0]

theorem onceP_law : (∀ h s, 0 ≤ onceP h s) ∧ ∀ h, ∑ s, onceP h s = 1 := by
  refine ⟨fun h s => ?_, fun h => ?_⟩
  · unfold onceP; split_ifs <;> fin_cases s <;> norm_num
  · unfold onceP; split_ifs <;> rw [Fin.sum_univ_three] <;> norm_num

theorem onceP_once : ∀ h, Reach onceP h → surgesIn three h ≤ 1
  | [], _ => Nat.zero_le _
  | s :: h, hr => by
      have h1 := onceP_once h hr.2
      have h2 := hr.1
      rw [surges_cons]
      by_cases h3 : surgesIn three h = 0
      · split_ifs <;> omega
      · unfold onceP at h2
        rw [ite_eq_right h3] at h2
        have h4 : three s ≠ Disturbance.costSurge := by
          fin_cases s
          · decide
          · decide
          · norm_num at h2
        rw [ite_eq_right h4]; exact h1

/-- What a cut, then a surge, then a quiet date do under the levy without a
reserve: two failures in a row, and then a repair at twice the first cost. -/
theorem three_steps :
    ¬ FinancingOpen (stateAt three canonicalInstitutionalState (refill 0) [1]) ∧
    ¬ FinancingOpen (stateAt three canonicalInstitutionalState (refill 0) [2, 1]) ∧
    FinancingOpen (stateAt three canonicalInstitutionalState (refill 0) [0, 2, 1]) ∧
    (stateAt three canonicalInstitutionalState (refill 0) [0, 2, 1]).budget = 200 ∧
    levyAt three canonicalInstitutionalState (refill 0) [2, 1] = 400 := by
  have hv := canonical_institutional_viability
  rw [open_iff hv, open_iff hv, open_iff hv]
  decide

/-- **Witness (PROVED).** Yearly numbers, votes by claims, a budget cut, and a
surge that doubles the cost of administration for good. A first levy costs half
a percent of output, and the highest 2%. On every tree of three dates or more a
cut and then a surge close financing twice in a row. The next quiet date opens
it again at the doubled cost. -/
theorem surge_witness :
    ∃ m0 M c, 0 < m0 ∧ m0 ≤ yearD.P.K0 ∧ yearD.P.K0 ≤ M ∧ 0 < c ∧
      ∀ (T : ℕ) [Fintype (RHist onceP T)] [DecidableEq (RHist onceP T)], 3 ≤ T → ∃ z a,
        SurgeVotes three canonicalInstitutionalState onceP T 0 yearD (1 / 20000) c z a ∧
        (∀ n, (∃ k, (reachTree onceP T).par k = some n) → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
        ∃ n1 n2 n3 : RHist onceP T, (reachTree onceP T).par n2 = some n1 ∧
          (reachTree onceP T).par n3 = some n2 ∧
          ¬ FinancingOpen (stateAt three canonicalInstitutionalState (lastFree T (refill 0))
            (nodeList n1.1)) ∧
          ¬ FinancingOpen (stateAt three canonicalInstitutionalState (lastFree T (refill 0))
            (nodeList n2.1)) ∧
          FinancingOpen (stateAt three canonicalInstitutionalState (lastFree T (refill 0))
            (nodeList n3.1)) ∧
          (stateAt three canonicalInstitutionalState (lastFree T (refill 0))
            (nodeList n3.1)).budget = 200 := by
  obtain ⟨m0, M, c, h1, h2, h3, h4, h⟩ := votes_surge yearD_base (u := 1 / 20000) (by norm_num) 1
  refine ⟨m0, M, c, h1, h2, h3, h4, fun T _ _ hT => ?_⟩
  obtain ⟨z, a, e1, e2, -⟩ := h (Fin 3) three canonicalInstitutionalState onceP T 0
    canonical_institutional_viability canonical_tight.1 (fun h hr _ => onceP_once h hr)
    onceP_law.1 onceP_law.2 (by rw [canonical_tight.2]; norm_num)
  have r1 : Reach onceP [1] := ⟨by norm_num [onceP, surgesIn], trivial⟩
  have r2 : Reach onceP [2, 1] := ⟨by norm_num [onceP, surgesIn, three], r1⟩
  have r3 : Reach onceP [0, 2, 1] := ⟨by unfold onceP; split_ifs <;> norm_num, r2⟩
  obtain ⟨n1, g1⟩ := node_exists (T := T) [1] r1 (by show 1 ≤ T; omega)
  obtain ⟨n2, g2⟩ := node_exists (T := T) [2, 1] r2 (by show 2 ≤ T; omega)
  obtain ⟨n3, g3⟩ := node_exists (T := T) [0, 2, 1] r3 hT
  obtain ⟨s1, s2, s3, s4, -⟩ := three_steps
  refine ⟨z, a, e1, e2, n1, n2, n3, par_of_cons (s := 2) (by rw [g1, g2]),
    par_of_cons (s := 0) (by rw [g2, g3]), ?_, ?_, ?_, ?_⟩
  · rw [state_lastFree _ (len_le n1), g1]; exact s1
  · rw [state_lastFree _ (len_le n2), g2]; exact s2
  · rw [state_lastFree _ (len_le n3), g3]; exact s3
  · rw [state_lastFree _ (len_le n3), g3]; exact s4

end Witness

end CompleteLoopRepairSurge

#print axioms CompleteLoopRepairSurge.surges_cons
#print axioms CompleteLoopRepairSurge.cost_surges
#print axioms CompleteLoopRepairSurge.open_iff
#print axioms CompleteLoopRepairSurge.refill_stock
#print axioms CompleteLoopRepairSurge.refill_zero
#print axioms CompleteLoopRepairSurge.refill_tight
#print axioms CompleteLoopRepairSurge.refill_le
#print axioms CompleteLoopRepairSurge.refill_row
#print axioms CompleteLoopRepairSurge.endless_surge_NEGATIVE
#print axioms CompleteLoopRepairSurge.all_output_NEGATIVE
#print axioms CompleteLoopRepairSurge.votes_surge
#print axioms CompleteLoopRepairSurge.onceP_law
#print axioms CompleteLoopRepairSurge.onceP_once
#print axioms CompleteLoopRepairSurge.three_steps
#print axioms CompleteLoopRepairSurge.surge_witness
