import CompleteLoopRepairTree
import CompleteLoopTreeRangeWitness

namespace CompleteLoopRepairEquilibrium

open Finset
open InstitutionalAccessControl DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopRepairRisk CompleteLoopRepairTree
  CrraGeneralSigma
open CompleteLoopTreeRange hiding run_floor

universe w'

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]

/-! ## The equilibrium and the chain on it -/

section Main

variable {St : Type w'} [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
  (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
  [DecidableEq (RHist P T)]

omit [DecidableEq J] in
/-- The economy's links do not depend on the utilities. -/
theorem econAt_util {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
    {P : List St → St → ℝ} {T : ℕ} {E : Econ I κ J} {w : ℝ → ℝ} {ut ut' : I → ℝ → ℝ}
    {S : RHist P T → ℝ} {a : I → RHist P T → ℝ} {n : RHist P T}
    (h : EconAt e x0 f P T E w ut S a n) : EconAt e x0 f P T E w ut' S a n :=
  ⟨h.owned, h.dues, h.covers, h.compute, h.income, h.saving, h.carried, h.goods⟩

/-- **The core's own equilibrium with the institution in it.** Households
have CRRA utility. The plans clear the market. Each is best among the
feasible plans that always consume something, and consumes at least `d > 0`
everywhere. Capital at each node is between `lo n` and `M`. The weights are
patience to the date times the chance of the node. The milestone chain holds
at every node. -/
structure CoreEquilibrium (E : Econ I κ J) (w : ℝ → ℝ) (lo : RHist P T → ℝ) (M d : ℝ)
    (S : RHist P T → ℝ) (a : I → RHist P T → ℝ) : Prop where
  d_pos : 0 < d
  /-- An equilibrium when utility is held flat below `d`, the level that no
  household ever consumes less than. -/
  flat_eq : TreeEq (instTree e x0 f P T E w fun j => flat (E.σ j) d) S a
  best : ∀ j b, Feasible (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) S j b →
    (∀ n, 0 < cnsA (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) S j b n) →
    valA (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) S j b
      ≤ valA (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) S j (a j)
  consumes : ∀ j n, d ≤ cnsA (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) S j (a j) n
  band : ∀ n, lo n ≤ Kof (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) S n ∧
    Kof (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) S n ≤ M
  weights : ProbWeights (instTree e x0 f P T E w fun j => crraUtility (E.σ j)) E.P.β
    fun n => nodeProb P n.1
  chain : ∀ n, EconAt e x0 f P T E w (fun j => crraUtility (E.σ j)) S a n ∧
    EventAt e x0 f P T n ∧
    (NodeOpen e x0 f n.1 ↔ InstAt x0 (stateAt e x0 f (nodeList n.1))) ∧
    (¬ NodeOpen e x0 f n.1 → ClosedAt e x0 f P T E w (fun j => crraUtility (E.σ j)) S a n)

variable {e x0 f P T}

/-- A solved tree with the institution's levy, switch and chances gives the
chain at every node. -/
theorem core_of_solved {E : Econ I κ J} (H : Tech E) (hx0 : InstitutionalViability x0)
    (hP0 : ∀ h s, 0 ≤ P h s) (hP1 : ∀ h, ∑ s, P h s = 1) {w : ℝ → ℝ} (hw : UnitCost E w)
    {lo : RHist P T → ℝ} {M : ℝ} (hlo : ∀ n, 0 < lo n)
    (hcov : ∀ n, Covers E w (nodeLevy e x0 f n.1) (lo n))
    (h : TreeSolved E (rent E.P) (reachTree P T) (fun n K => nodeLevy e x0 f n.1 * w K)
      (fun n => nodeKappa e x0 f n.1) (fun n => nodeProb P n.1) lo M) :
    ∃ d S a, CoreEquilibrium e x0 f P T E w lo M d S a := by
  obtain ⟨d, hd, S, a, hS, hband, hc, hbest⟩ := h
  obtain ⟨hw1, -, hch⟩ := tree_chain (ut := fun j => flat (E.σ j) d) H hx0 hP0 hP1 hw hS hlo
    (fun n => (hband n).1) hcov
  exact ⟨d, S, a, hd, hS, hbest, hc, hband,
    ⟨hw1.β_pos, hw1.p_pos, hw1.p_root, hw1.p_children, hw1.π_eq⟩,
    fun n => ⟨econAt_util (hch n).1, (hch n).2.1, (hch n).2.2.1, (hch n).2.2.2⟩⟩

/-- The institution's levy, switch and chances meet the conditions of the
existence proof, when each levy costs at most the share `lbar` of output. -/
theorem inst_data {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar) (hP0 : ∀ h s, 0 ≤ P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) {u : ℝ} (hu : 0 ≤ u)
    (hlev : ∀ n : RHist P T, nodeLevy e x0 f n.1 * u ≤ lbar) :
    NodeData E lbar (reachTree P T) (fun n K => nodeLevy e x0 f n.1 * shareCost E u K)
      (fun n => nodeKappa e x0 f n.1) (fun n => nodeProb P n.1) := by
  have hw := reach_weights (T := T) hP0 hP1 (E := instTree e x0 f P T E (shareCost E u)
    fun _ c => c) rfl H.reg.β_pos fun j n => rfl
  have hY : ∀ {K}, 0 < K → 0 < E.Y K := fun hK => Y_pos (.of_plain H) hK
  refine ⟨hw.p_pos, hw.p_children, fun n => ?_, fun n => ?_, fun n => ?_, fun n K hK => ?_,
    fun n K hK => ?_⟩
  · unfold nodeKappa; split_ifs <;> norm_num
  · unfold nodeKappa; split_ifs <;> norm_num
  · exact continuousOn_const.mul (continuousOn_const.mul H.toPrim.Y_cont)
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu (hY hK).le)
  · show nodeLevy e x0 f n.1 * (u * E.Y K) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlev n) (hY hK).le

end Main

/-- **The milestone chain at every node, for the core's own households
(PROVED).** The conditions are on technology, patience, labour and the levy
rule alone. One lower level `m` and one upper level `M` serve every
institution, every set of shocks and chances, every levy rule that costs at
most the share `lbar` of output, and every finite length of the tree. On each
there is an equilibrium with production in which households plan for the
chance that a repair fails, and the chain holds at every node. The floor of
capital falls by the factor `1 - δ` for each closure in the run before a
node (`lowK`). -/
theorem institution_equilibrium [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) {u : ℝ} (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
        [DecidableEq (RHist P T)], InstitutionalViability x0 → (∀ h s, 0 ≤ P h s) →
        (∀ h, ∑ s, P h s = 1) → (∀ n : RHist P T, nodeLevy e x0 f n.1 * u ≤ lbar) →
        ∃ d S a, CoreEquilibrium e x0 f P T E (shareCost E u)
          (lowK E (reachTree P T) (fun n => nodeKappa e x0 f n.1) m) M d S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := tree_from_plain.{w'} H hδ1 hℓ hσ
  refine ⟨m, M, h1, h2, h3, fun St _ e x0 f P T _ _ hx0 hP0 hP1 hlev => ?_⟩
  have hT : Tech E := .of_plain H
  have hpos := fun n => lowK_pos (tr := reachTree P T) (kap := fun n => nodeKappa e x0 f n.1)
    H.toPrim hδ1 h1 n
  exact core_of_solved hT hx0 hP0 hP1 (shareCost_ok hT hu) hpos
    (fun n => (share_covers_iff hT (hpos n)).2 (by linarith [hlev n, H.levy]))
    (h _ _ _ _ _ (inst_data H hP0 hP1 hu hlev))

end CompleteLoopRepairEquilibrium
