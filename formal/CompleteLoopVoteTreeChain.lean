/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTree
import CompleteLoopRepairTree

/-!
# The milestone chain on the tree, with votes in it

Work in progress.
-/

namespace CompleteLoopVoteTreeChain

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteTree CrraGeneralSigma

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Goods at a node -/

section Goods

variable [Fintype Nd] {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}

/-- Claims brought into a node add up to its capital. -/
theorem owned_all (hx : ∑ j, V.x0 j = 1) (hv : VoteEq V plain z a) (n : Nd) :
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n := by
  show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m) = match V.tr.par n with
      | none => V.P.K0
      | some m => plain m (z m 0)
  rcases V.tr.par n with _ | m
  · show ∑ j, V.x0 j * V.P.K0 = V.P.K0
    rw [← sum_mul, hx, one_mul]
  · exact (hv.clear m).symm

/-- What household `j` consumes at a node. -/
noncomputable def cons (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  cN (frame V fun j => crraUtility (V.σ j)) (nums V plain z).1 (nums V plain z).2 j (a j) n

/-- **Goods balance at every node (PROVED).** Consumption, capital carried
out, the voted investment in capacity, the levy, the running cost of the
compute in use and the cost of work use up output and the undepreciated
capital. The rent that is not invested is part of consumption or of capital
carried out, so no goods are lost when compute is scarce. -/
theorem goods_vote (hx : ∑ j, V.x0 j = 1) (hℓ : ∑ j, V.ℓ j = 1) (hP : MktReg V.prod)
    (hv : VoteEq V plain z a) (n : Nd) (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) :
    ∑ j, cons V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
        + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
        + (1 - V.prod.α - V.prod.γ - V.prod.ω) * yN V plain z n
      = yN V plain z n + (1 - V.P.δ) * kN V plain z n := by
  have h1 : ∑ j, cons V z a j n = capI V plain z n + wgN V plain z n - z n 0 := by
    show ∑ j, (capI V plain z n / kN V plain z n
      * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n + V.ℓ j * wgN V plain z n - a j n) = _
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, owned_all hx hv n, ← sum_mul, hℓ, one_mul,
      div_mul_cancel₀ _ hK.ne', hv.clear n]
  have h2 : rnN V plain z n = V.prod.γ * yN V plain z n
      - V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) := hP.rn_eq hC hK
  rw [h1]
  unfold capI wgN
  rw [h2]
  ring

/-- **At a closed node capital wears out (PROVED).** -/
theorem closed_wears (hx : ∑ j, V.x0 j = 1) (hv : VoteEq V plain z a) {n : Nd}
    (h0 : V.kap n = 0) :
    (∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n) ∧
      z n 0 ≤ (1 - V.P.δ) * kN V plain z n := by
  have h1 := fun j => ((hv.best j).1 n).2 h0
  refine ⟨h1, ?_⟩
  rw [hv.clear n, ← owned_all hx hv n, mul_sum]
  exact sum_le_sum fun j _ => h1 j

end Goods

/-! ## What decides the split -/

section Split

variable [Fintype Nd] {V : VTree Nd I κ J} {ρ : Nd → ℝ → ℝ} {z : Plan Nd} {a : I → Nd → ℝ}

/-- A household that gets more income at one node, and no less at any other,
gains: it can keep its plan. -/
theorem gains_of_more (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {j : I} {n n0 : Nd} {y' : I → Nd → ℝ}
    (hle : ∀ k, (nums V ρ z).2 j k ≤ y' j k) (hlt : (nums V ρ z).2 j n0 < y' j n0) :
    Gains V a j n (nums V ρ z).1 (nums V ρ z).2 y' := by
  obtain ⟨h1, h2⟩ := more_income (one_pos.trans (hσ j)) (hσ j).ne' (hπ j) (hv.best j).2.1 hle hlt
  exact ⟨a j, (hv.best j).1, fun _ _ => rfl, h1, h2⟩

/-- **When a decisive coalition would rather have another split, that split
is not in force (PROVED).** Members with less labour than claims want labour
to pay, the others want capital to pay. -/
theorem split_moves (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {n : Nd} (hY : 0 < V.lam n * yN V ρ z n) {G : Finset I}
    (hG : VotingPower.Decisive (V.rule.weights (xN V ρ z a n)) V.rule.quota G) {τ : ℝ}
    (hτ : τ ∈ Set.Icc V.tlo V.thi) :
    ¬ ∀ i ∈ G, 0 < (τ - z n 2) * (V.ℓ i - xN V ρ z a n i) := by
  classical
  intro hall
  refine hv.split_unbeaten n τ hτ ⟨G, hG, fun i hi => ?_⟩
  have h1 : ∀ k, ySplit V ρ z a n τ i k = (nums V ρ z).2 i k
      + if k = n then (V.lam n * yN V ρ z n) * ((τ - z n 2) * (V.ℓ i - xN V ρ z a n i)) else 0 :=
    fun k => by unfold ySplit; congr 1; split_ifs <;> ring
  have h2 := mul_pos hY (hall i hi)
  refine gains_of_more hσ hπ hv (n0 := n) (fun k => ?_) ?_
  · rw [h1]; split_ifs
    · linarith
    · linarith
  · rw [h1, ite_eq_left rfl]; linarith

/-- **Owners with a majority put the levy on labour (PROVED).** -/
theorem split_low (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {n : Nd} (hY : 0 < V.lam n * yN V ρ z n) {G : Finset I}
    (hG : VotingPower.Decisive (V.rule.weights (xN V ρ z a n)) V.rule.quota G)
    (hx : ∀ i ∈ G, V.ℓ i < xN V ρ z a n i) : z n 2 = V.tlo := by
  have hm := hv.split_mem n
  by_contra hne
  have hlt : V.tlo < z n 2 := lt_of_le_of_ne hm.1 (Ne.symm hne)
  exact split_moves hσ hπ hv hY hG ⟨le_rfl, hm.1.trans hm.2⟩ fun i hi =>
    mul_pos_of_neg_of_neg (by linarith) (by linarith [hx i hi])

/-- **Workers with a majority put the levy on capital (PROVED).** -/
theorem split_high (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < V.P.β j ^ V.tr.rank n * V.pr n)
    (hv : VoteEq V ρ z a) {n : Nd} (hY : 0 < V.lam n * yN V ρ z n) {G : Finset I}
    (hG : VotingPower.Decisive (V.rule.weights (xN V ρ z a n)) V.rule.quota G)
    (hx : ∀ i ∈ G, xN V ρ z a n i < V.ℓ i) : z n 2 = V.thi := by
  have hm := hv.split_mem n
  by_contra hne
  have hlt : z n 2 < V.thi := lt_of_le_of_ne hm.2 hne
  exact split_moves hσ hπ hv hY hG ⟨hm.1.trans hm.2, le_rfl⟩ fun i hi =>
    mul_pos (by linarith) (by linarith [hx i hi])

end Split

/-! ## The institution's tree -/

section Inst

variable {St : Type*} (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
  (P : List St → St → ℝ) (T : ℕ)

/-- **The voting economy with the institution in it.** Its nodes are the
histories of shocks that the law can produce. The levy rule sets how many
units are raised at a node, and a unit costs the share `u` of output. A
repair that failed closes financing. The households vote on who pays and on
new capacity, above the floor `cl`. -/
noncomputable def voteInst (D : VData I κ J) (u : ℝ) (cl : RHist P T → ℝ) : VTree (RHist P T) I κ J where
  toVData := D
  tr := reachTree P T
  lam := fun n => nodeLevy e x0 f n.1 * u
  kap := fun n => nodeKappa e x0 f n.1
  pr := fun n => nodeProb P n.1
  cl := cl

variable {e x0 f P T} {D : VData I κ J} {u : ℝ}

/-- **The economy's links at a node, with the votes.** -/
structure VoteAt [Fintype (RHist P T)] (V : VTree (RHist P T) I κ J) (z : Plan (RHist P T))
    (a : I → RHist P T → ℝ) (n : RHist P T) : Prop where
  /-- Capital is owned: the claims brought in add up to it. -/
  owned : 0 < kN V plain z n ∧
    ∑ j, ain (frame V fun j => crraUtility (V.σ j)) j (a j) n = kN V plain z n
  /-- Contracts: capital and labour pay the levy in the voted split, and what
  is left for each is positive. -/
  dues : z n 2 * V.lam n * yN V plain z n + (1 - z n 2) * V.lam n * yN V plain z n
      = V.lam n * yN V plain z n ∧
    0 < V.prod.α - z n 2 * V.lam n ∧ 0 < wgN V plain z n
  /-- Production: compute earns a rent exactly when capacity is short. -/
  compute : 0 ≤ rnN V plain z n ∧
    (0 < rnN V plain z n ↔ cap V z n < V.prod.D (kN V plain z n))
  /-- Income: claims earn capital income and the rent that is not invested. -/
  income : ∑ j, (nums V plain z).1 n * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n
      = capI V plain z n
  /-- Saving: no debt, and consumption is positive. -/
  saving : ∀ j, 0 ≤ a j n ∧ 0 < cons V z a j n
  /-- Ownership passes on: capital carried out is the claims carried out. -/
  carried : z n 0 = ∑ j, a j n
  /-- Investment is paid from the rent, and builds the next nodes' capacity. -/
  capacity : 0 ≤ iN V plain z n ∧ iN V plain z n ≤ rnN V plain z n ∧
    ∀ k, V.tr.par k = some n → cap V z k = (1 - V.dc) * cap V z n + iN V plain z n / V.bc
  /-- Governance: at this node no decisive coalition gains from another split
  or another investment share. -/
  votes : (∀ τ ∈ Set.Icc V.tlo V.thi, ¬ Moves V plain z a n (ySplit V plain z a n τ)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ Moves V plain z a n (yInv V plain z a n θ)
  /-- Settlement: goods balance. -/
  goods : ∑ j, cons V z a j n + z n 0 + iN V plain z n + V.lam n * yN V plain z n
      + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n)
      + (1 - V.prod.α - V.prod.γ - V.prod.ω) * yN V plain z n
    = yN V plain z n + (1 - V.P.δ) * kN V plain z n

/-- What a failed repair leaves in the voting economy. -/
def VoteClosed [Fintype (RHist P T)] (V : VTree (RHist P T) I κ J) (z : Plan (RHist P T))
    (a : I → RHist P T → ℝ) (n : RHist P T) : Prop :=
  ¬ InstitutionalViability (stateAt e x0 f (nodeList n.1)) ∧
  (∀ j, a j n ≤ (1 - V.P.δ) * ain (frame V fun j => crraUtility (V.σ j)) j (a j) n) ∧
  z n 0 ≤ (1 - V.P.δ) * kN V plain z n

end Inst

/-! ## Facts of any vote equilibrium in the band -/

section Band

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) {z : Plan Nd} {a : I → Nd → ℝ}
include h

/-- The capacity, the split and the share are in the box, whatever carried
capital does. -/
theorem in_box (hv : VoteEq V (hold ψ M) z a) : ∃ MM, z ∈ ZBox V MM ch := by
  have hS : ∀ n, 0 ≤ z n 0 := fun n => by
    rw [hv.clear n]; exact sum_nonneg fun j _ => ((hv.best j).1 n).1
  -- up the ranks: capacity below rank `r` is in its range, so at `r` too
  have key : ∀ r n, V.tr.rank n = r → z n 1 ∈ Set.Icc (V.cl n) ch := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro n hn
      classical
      set w : Plan Nd := fun m => if V.tr.rank m < r then z m else ![0, V.cl m, z m 2, z m 3] with hw
      set z' : Plan Nd := fun m => ![z m 0, w m 1, z m 2, z m 3] with hz'
      have hz'b : z' ∈ ZBox V (∑ m, z m 0) ch := fun m => by
        refine ⟨⟨hS m, single_le_sum (f := fun m => z m 0) (fun i _ => hS i) (mem_univ m)⟩, ?_,
          hv.split_mem m, hv.share_mem m⟩
        show w m 1 ∈ _
        by_cases hm : V.tr.rank m < r
        · rw [hw]; simp only [ite_eq_left hm]; exact ih _ hm m rfl
        · rw [hw]; simp only [ite_eq_right hm]
          exact ⟨le_rfl, h.cl_le m⟩
      have hk : ∀ m, kN V (hold ψ M) z' m = kN V (hold ψ M) z m := fun m => rfl
      have hc : cap V z' n = cap V z n := by
        unfold cap
        rcases hp : V.tr.par n with _ | m
        · rfl
        · have : V.tr.rank m < r := by have := V.tr.rank_par n m hp; omega
          show w m 1 = z m 1
          rw [hw]; simp only [ite_eq_left this]
      have ho : capOut V (hold ψ M) z' n = capOut V (hold ψ M) z n := by
        unfold capOut iN spN topN rnN baseN
        rw [hc, hk]
        rfl
      rw [hv.build n, ← ho]
      exact capOut_mem h hz'b n
  exact ⟨∑ m, z m 0, fun n => ⟨⟨hS n, single_le_sum (f := fun m => z m 0) (fun i _ => hS i)
    (mem_univ n)⟩, key _ n rfl, hv.split_mem n, hv.share_mem n⟩⟩

end Band

/-! ## The chain -/

section Chain

variable [DecidableEq J] {St : Type*} [Fintype St] {e : St → Disturbance}
  {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {T : ℕ} {D : VData I κ J}
  {u : ℝ} {cl : RHist P T → ℝ} [Fintype (RHist P T)] [DecidableEq (RHist P T)] {lbar M ch : ℝ} {ψ : RHist P T → ℝ}

omit [DecidableEq J] in
/-- **The milestone chain at every node, with the votes in it (PARTIAL).**
Take any vote equilibrium on the tree of shocks whose capital stays in the
band. Households do best against the chances of failure. At every node the
economy's links hold: ownership, the levy in its voted split, compute's rent,
income, saving, investment paid from the rent and building capacity, both
ballots unbeaten, and goods that balance. The shock, the levy and the repair
link every node to its parent. The institution's links hold exactly where
financing is open. Where it is closed, claims fall and capital wears out.
What keeps this partial is the band, which is assumed here. -/
theorem vote_chain (hx0 : InstitutionalViability x0) (hP0 : ∀ h s, 0 ≤ P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (h : VHypT (voteInst e x0 f P T D u cl) lbar M ch ψ)
    {z : Plan (RHist P T)} {a : I → RHist P T → ℝ}
    (hv : VoteEq (voteInst e x0 f P T D u cl) plain z a)
    (hr : ∀ n, Inner (voteInst e x0 f P T D u cl) n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) :
    ProbWeights (frame (voteInst e x0 f P T D u cl) fun j => crraUtility (D.σ j)) D.P.β
      (fun n => nodeProb P n.1) ∧
    (∀ j, BestN (frame (voteInst e x0 f P T D u cl) fun j => crraUtility (D.σ j)) (D.σ j)
      (nums (voteInst e x0 f P T D u cl) plain z).1 (nums (voteInst e x0 f P T D u cl) plain z).2 j
      (a j)) ∧
    ∀ n, VoteAt (voteInst e x0 f P T D u cl) z a n ∧ EventAt e x0 f P T n ∧
      (NodeOpen e x0 f n.1 ↔ InstAt x0 (stateAt e x0 f (nodeList n.1))) ∧
      (¬ NodeOpen e x0 f n.1 →
        VoteClosed (e := e) (x0 := x0) (f := f) (voteInst e x0 f P T D u cl) z a n) := by
  obtain ⟨MM, hz⟩ := in_box h ((voteEq_hold_iff hr).1.mpr hv)
  have ek := kN_plain (V := voteInst e x0 f P T D u cl) hr
  have es := spN_plain (V := voteInst e x0 f P T D u cl) hr
  refine ⟨reach_weights hP0 hP1 rfl h.reg.β_pos fun j n => rfl, hv.best, fun n => ?_⟩
  have hK : 0 < kN (voteInst e x0 f P T D u cl) plain z n := by rw [← ek]; exact kN_pos h z n
  have hC := cap_pos h hz n
  have hin := owned_all h.x0_sum hv n
  have hY : 0 < yN (voteInst e x0 f P T D u cl) plain z n := h.mreg.Y_pos hC hK
  obtain ⟨-, -, hα, hω⟩ := split_pos h hz n
  have hsp := spN_bounds h hz n (hz n).2.2.2
  rw [es] at hsp
  have hrn : rnN (voteInst e x0 f P T D u cl) (hold ψ M) z n
      = rnN (voteInst e x0 f P T D u cl) plain z n := by unfold rnN; rw [ek]
  rw [hrn] at hsp
  refine ⟨⟨⟨hK, hin⟩, ⟨by ring, hα, mul_pos hω hY⟩, ⟨h.mreg.rn_nonneg hC hK, h.mreg.rn_pos_iff hC hK⟩,
    ?_, fun j => ⟨((hv.best j).1 n).1, (hv.best j).2.1 n⟩, hv.clear n,
    ⟨hsp.1, hsp.2.1, fun k hk => ?_⟩, ⟨hv.split_unbeaten n, hv.invest_unbeaten n⟩,
    goods_vote h.x0_sum h.ℓ_sum h.mreg hv n hK hC⟩, event_at hx0 n, (instAt_iff hx0 _).symm,
    fun hn => ?_⟩
  · rw [← mul_sum, hin]
    exact div_mul_cancel₀ _ hK.ne'
  · have e1 : cap (voteInst e x0 f P T D u cl) z k = z n 1 := by unfold cap; rw [hk]
    rw [e1, hv.build n]
    unfold capOut
    exact ite_eq_left ⟨k, hk⟩
  · have h0 : (voteInst e x0 f P T D u cl).kap n = 0 := ite_eq_right hn
    exact ⟨fun hv => hn ((viable_iff_open hx0 _).1 hv), closed_wears h.x0_sum hv h0⟩

end Chain

end CompleteLoopVoteTreeChain
