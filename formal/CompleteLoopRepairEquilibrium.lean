/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairTree
import CompleteLoopTreeRangeWitness

/-!
# The milestone chain under real uncertainty, with nothing assumed about the equilibrium

**Status: PROVED.**

`CompleteLoopRepairTree.tree_chain` proves the milestone chain at every node
of the tree of shocks, for any equilibrium with capital above a floor. This
file supplies the equilibrium and the floor, from
`CompleteLoopTreeRange.tree_from_plain`. The households are the core's own,
with CRRA utility.

## Results

- `institution_equilibrium` (**PROVED**): the conditions are on technology,
  patience, labour and the levy rule alone. For every institution that starts
  viable, every finite set of shocks with chances that may depend on the
  whole past, every levy rule that costs at most the share `lbar` of output,
  and every finite length, an equilibrium with production exists. In it
  households plan for the chance that a repair fails and financing closes,
  and cannot borrow. The chain holds at every node (`CoreEquilibrium`). The
  levels `m` and `M` that bound capital are the same for all of them.
- `raise_runBefore` (**PROVED**): with a levy that rises after a failure to
  cover the next shock, no node has more than one closure behind it. So one
  floor of capital serves trees of every length.
- `institution_goods` (**PROVED**): the same chain when a unit of funding
  costs a fixed amount of goods, if the levy is small enough at the floor.

## Witnesses

- `react_witness`: yearly numbers, a budget cut with chance `1/4`, and a levy
  of 1.5% of output that goes to 2% after a failure. The chain holds at every
  node of a tree of every length, with one floor of capital. `react_nodes`:
  the first cut closes financing, and the higher levy reopens it at every
  node that follows, a second cut included.
- `flat_witness`: the flat levy of 1.5% has an equilibrium at every length too.
- `fixed_cost_witness_NEGATIVE`: at one and the same fixed cost of a unit in
  goods, the levy that reacts has an equilibrium at every length, and the
  flat levy has none on a long tree.

## Remaining gaps

- **The horizon is finite.** Any length is allowed, and `m` and `M` do not
  depend on it. At the last date everything is consumed, and the levy set
  there buys no repair. `CompleteLoopRepairInfinite` has no last date.
- **Nothing in the economy changes the levy yet.** The levy rule is given.
  When the levy is a share of output, the economy reaches the institution
  only through whether wages can pay. Votes are to set the levy.
- **The levies in the witnesses pile up.** The institution uses 100 units a
  date. Levies of 150 leave a stock that grows by 50 on every quiet date, until
  a cut destroys it (`CompleteLoopRepairLedger.levy_150_NEGATIVE`). The witness
  in `CompleteLoopRepairInfinite` uses the levy that leaves nothing over.
- **Compute capacity is free.** It is the same at every node, costs nothing and
  never wears out. Votes on investment, paid from the rent, are to close this.
- **Zero consumption.** Plans are best among the feasible plans that always
  consume something. CRRA utility with curvature above one is minus infinity
  at zero, which a real function cannot say. `flat_eq` has the equilibrium
  against all feasible plans, with utility held flat below a level that no
  household ever reaches.
- **Limits of the existence proof.** Curvature is above one for every
  household, every household has some labour, and depreciation is strictly
  between zero and one. `m` and `M` are proved to exist and not computed.
- **No trade in old claims at a closed node**, as in `CompleteLoopRepairRisk`.
- Uniqueness is not claimed. The yearly numbers are an example and are not
  fitted to data.
-/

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
  obtain ⟨d, hd, -, S, a, hS, hband, hc, hbest⟩ := h 1 one_pos
  obtain ⟨hw1, -, hch⟩ := tree_chain (ut := fun j => flat (E.σ j) d) H hx0 hP0 hP1 hw hS hlo
    (fun n => (hband n).1) hcov
  exact ⟨d, S, a, hd, hS, hbest, hc, hband,
    ⟨hw1.β_pos, hw1.p_pos, hw1.p_root, hw1.p_children, hw1.π_eq⟩,
    fun n => ⟨econAt_util (hch n).1, (hch n).2.1, (hch n).2.2.1, (hch n).2.2.2⟩⟩

omit [DecidableEq J] in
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

/-! ## The run of closures, and a fixed cost in goods -/

section Runs

variable {Nd : Type*} {tr : CompleteLoopTree.Tree Nd} {kap : Nd → ℝ}

/-- The run of closures before a node is at most its date. -/
theorem runBefore_le (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (n : Nd) :
    runBefore tr kap n ≤ tr.rank n := by
  classical
  refine Tree.induction tr (fun n => runBefore tr kap n ≤ tr.rank n) (fun n hn => ?_)
    (fun n i hni ih => ?_) n
  · unfold runBefore; rw [hn]; exact Nat.zero_le _
  · have h1 : runBefore tr kap n = run tr kap i := by unfold runBefore; rw [hni]
    rw [h1, run_eq, tr.rank_par n i hni]
    split_ifs <;> omega

omit [DecidableEq J] in
/-- A run of at most `k` closures leaves the floor at `m (1 - δ) ^ k` or more. -/
theorem lowK_ge {E : Econ I κ J} (hδ0 : 0 ≤ E.P.δ) (hδ1 : E.P.δ < 1) {m : ℝ}
    (hm : 0 < m) (hmK : m ≤ E.P.K0) {k : ℕ} {n : Nd} (hk : runBefore tr kap n ≤ k) :
    m * (1 - E.P.δ) ^ k ≤ lowK E tr kap m n := by
  have hq0 : 0 ≤ 1 - E.P.δ := by linarith
  have hq1 : 1 - E.P.δ ≤ 1 := by linarith
  unfold lowK floorAt
  unfold runBefore at hk
  rcases hp : tr.par n with _ | i
  · have := pow_le_one₀ (n := k) hq0 hq1
    show _ ≤ E.P.K0
    nlinarith
  · rw [hp] at hk
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1 hk) hm.le

end Runs

/-- **Under a levy that reacts, no node has more than one closure behind it
(PROVED).** So one floor of capital serves trees of every length. -/
theorem raise_runBefore_on {St Nd : Type*} {tr : CompleteLoopTree.Tree Nd}
    {hl : Nd → List St} {e : St → Disturbance} {x0 : InstitutionalState}
    {P : List St → St → ℝ} (hf : Follows tr hl P) (hx0 : InstitutionalViability x0) {lo hi : ℕ}
    (hcost : ∀ h s, Reach P (s :: h) → ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi) (n : Nd) :
    runBefore tr (fun n => switchAt e x0 (raiseRule lo hi) (hl n)) n ≤ 1 := by
  classical
  set kap : Nd → ℝ := fun n => switchAt e x0 (raiseRule lo hi) (hl n) with hkap
  have h1 : ∀ n, kap n = 1 ↔ FinancingOpen (stateAt e x0 (raiseRule lo hi) (hl n)) := fun n => by
    show switchAt e x0 (raiseRule lo hi) (hl n) = 1 ↔ _
    unfold switchAt; split_ifs with h <;> simp [h]
  have hkey : ∀ n, runBefore tr kap n ≤ 1 ∧
      (kap n = 1 → run tr kap n = 0) ∧
      (kap n ≠ 1 → run tr kap n ≤ 1) := by
    refine Tree.induction tr _ (fun n hn => ?_) (fun n i hni ih => ?_)
    · have h0 : runBefore tr kap n = 0 := by unfold runBefore; rw [hn]
      rw [run_eq, h0]
      exact ⟨Nat.zero_le _, fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩
    · have hb : runBefore tr kap n = run tr kap i := by
        unfold runBefore; rw [hni]
      by_cases hi1 : kap i = 1
      · have h0 := ih.2.1 hi1
        rw [run_eq, hb, h0]
        exact ⟨Nat.zero_le _, fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h]⟩
      · have hr := ih.2.2 hi1
        have hn1 : kap n = 1 := (h1 n).2
          (raise_reopens_on hf hx0 hcost hni fun ho => hi1 ((h1 i).2 ho))
        rw [run_eq, hb]
        exact ⟨hr, fun h => by rw [ite_eq_left h]; omega, fun h => absurd hn1 h⟩
  exact (hkey n).1

/-- The same on the tree up to date `T`. -/
theorem raise_runBefore {St : Type*} {e : St → Disturbance} {x0 : InstitutionalState}
    (hx0 : InstitutionalViability x0) {P : List St → St → ℝ} {T lo hi : ℕ}
    (hcost : ∀ h s, Reach P (s :: h) → ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
      repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi) (n : RHist P T) :
    runBefore (reachTree P T) (fun n => nodeKappa e x0 (raiseRule lo hi) n.1) n ≤ 1 :=
  raise_runBefore_on reach_follows hx0 hcost n

/-- **The same chain when a unit of funding costs a fixed amount of goods
(PROVED).** With at most `k` closures behind any node, it is enough that the
levy costs at most the share `lbar` of output at capital `m (1 - δ) ^ k`. For
`k = T` the closures need no bound (`runBefore_le`). Under a levy that reacts
`k = 1` serves every length (`raise_runBefore`). -/
theorem institution_goods [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
        (f : LevyRule St) (P : List St → St → ℝ) (T : ℕ) [Fintype (RHist P T)]
        [DecidableEq (RHist P T)] (c : ℝ) (k : ℕ), InstitutionalViability x0 →
        (∀ h s, 0 ≤ P h s) → (∀ h, ∑ s, P h s = 1) → 0 ≤ c →
        (∀ n, runBefore (reachTree P T) (fun n => nodeKappa e x0 f n.1) n ≤ k) →
        (∀ n : RHist P T, nodeLevy e x0 f n.1 * c ≤ lbar * E.Y (m * (1 - E.P.δ) ^ k)) →
        ∃ d S a, CoreEquilibrium e x0 f P T E (goodsCost c)
          (lowK E (reachTree P T) (fun n => nodeKappa e x0 f n.1) m) M d S a := by
  have hT : Tech E := .of_plain H
  have p := H.toPrim
  obtain ⟨m, M, ed⟩ := tree_edges_exist p H.δ_pos hδ1 hℓ
    (by rw [H.out]; exact outR_ratio_zero H.reg H.shares)
    (by rw [H.out]; exact outR_ratio_inf H.reg H.shares)
  refine ⟨m, M, ed.m_pos, ed.m_le, ed.le_M,
    fun St _ e x0 f P T _ _ c k hx0 hP0 hP1 hc hk hlev => ?_⟩
  set kap : RHist P T → ℝ := fun n => nodeKappa e x0 f n.1
  have hbase : 0 < m * (1 - E.P.δ) ^ k := mul_pos ed.m_pos (pow_pos (by linarith) _)
  have hlow : ∀ n, m * (1 - E.P.δ) ^ k ≤ lowK E (reachTree P T) kap m n := fun n =>
    lowK_ge H.δ_pos.le hδ1 ed.m_pos ed.m_le (hk n)
  have hlbar : 0 ≤ lbar := (H.lam_nonneg 0).trans (H.lam_le 0)
  have hcap : ∀ n K, lowK E (reachTree P T) kap m n ≤ K →
      nodeLevy e x0 f n.1 * goodsCost c K ≤ lbar * E.Y K := fun n K hK =>
    (hlev n).trans (mul_le_mul_of_nonneg_left (p.Y_mono hbase ((hlow n).trans hK)) hlbar)
  have hw := reach_weights (T := T) hP0 hP1 (E := instTree e x0 f P T E (goodsCost c)
    fun _ c => c) rfl H.reg.β_pos fun j n => rfl
  refine core_of_solved hT hx0 hP0 hP1 (goodsCost_ok hT hc)
    (fun n => lowK_pos p hδ1 ed.m_pos n) (fun n => ?_)
    (tree_range p (rent_hyp H) hδ1 hℓ hσ ed (CompleteLoopTreeRange.run_floor p hδ1 ed.m_pos ed.m_le)
      ⟨hw.p_pos, hw.p_children, fun n => ?_, fun n => ?_, fun n => by
          unfold goodsCost; exact continuousOn_const,
        fun n K _ _ => mul_nonneg (Nat.cast_nonneg _) hc, fun n K hK _ => hcap n K hK⟩)
  · refine (hcap n _ le_rfl).trans_lt ?_
    exact mul_lt_mul_of_pos_right (by linarith [H.levy]) (p.Y_pos (lowK_pos p hδ1 ed.m_pos n))
  · unfold nodeKappa; split_ifs <;> norm_num
  · unfold nodeKappa; split_ifs <;> norm_num

/-! ## Witnesses in yearly numbers -/

section Yearly

open CompleteLoopTreeRangeWitness

theorem wit_reach_cut : ∀ k, Reach (cutLaw (1 / 4)) (List.replicate k Disturbance.budgetCut)
  | 0 => trivial
  | k + 1 => ⟨by rw [cutLaw, ite_eq_left rfl]; norm_num, wit_reach_cut k⟩

/-- A cut costs 200, so a smaller levy does not cover it. -/
theorem cut_fails {f : LevyRule Disturbance} {h : List Disturbance} (hr : Reach (cutLaw (1 / 4)) h)
    (hf : f h (stateAt id canonicalInstitutionalState f h) < 200) :
    ¬ Covered id canonicalInstitutionalState f h Disturbance.budgetCut := fun hc => by
  have h1 : repairCost (stateAt id canonicalInstitutionalState f h) Disturbance.budgetCut
      ≤ f h (stateAt id canonicalInstitutionalState f h) := hc
  rw [wit_cut f hr] at h1
  omega

/-- Every shock costs at most 200, whatever the levy rule and the past. -/
theorem wit_le (f : LevyRule Disturbance) {h : List Disturbance} {s : Disturbance}
    (hr : Reach (cutLaw (1 / 4)) (s :: h)) :
    repairCost (stateAt id canonicalInstitutionalState f h) s ≤ 200 := by
  rcases cutLaw_support hr.1 with rfl | rfl
  · rw [wit_cut f hr.2]
  · rw [mild_disturbed, wit_cost f h hr.2]; omega

theorem raise_le (h : List Disturbance) (x : InstitutionalState) :
    raiseRule 150 200 h x ≤ 200 := by
  unfold raiseRule; split_ifs <;> norm_num

theorem year_tech : Tech yearE := .of_plain yearE_plain

theorem year_num : yearE.P.δ = 2 / 25 ∧ yearE.P.K0 = 64 := by
  constructor <;> norm_num [yearE, scarceP, ordP, witY]

/-- **What the levy that reacts does (PROVED).** On any tree of two dates of
shocks or more: the levy starts at 150 and a cut costs more, so the first cut
closes financing. The levy set there is 200, and every node that follows is
open, a second cut included. Under a flat levy of 150 the second cut keeps
financing closed. -/
theorem react_nodes {T : ℕ} (hT : 2 ≤ T) :
    ∃ o c d : RHist (cutLaw (1 / 4)) T, nodeList o.1 = [] ∧
      nodeList c.1 = [Disturbance.budgetCut] ∧
      nodeList d.1 = [Disturbance.budgetCut, Disturbance.budgetCut] ∧
      nodeLevy id canonicalInstitutionalState (raiseRule 150 200) o.1 = 150 ∧
      ¬ NodeOpen id canonicalInstitutionalState (raiseRule 150 200) c.1 ∧
      nodeLevy id canonicalInstitutionalState (raiseRule 150 200) c.1 = 200 ∧
      (∀ n, (reachTree (cutLaw (1 / 4)) T).par n = some c →
        NodeOpen id canonicalInstitutionalState (raiseRule 150 200) n.1) ∧
      (reachTree (cutLaw (1 / 4)) T).par d = some c ∧
      ¬ NodeOpen id canonicalInstitutionalState (fun _ _ => 150) d.1 := by
  have hv := canonical_institutional_viability
  obtain ⟨o, ho⟩ := node_exists (P := cutLaw (1 / 4)) (T := T) _ (wit_reach_cut 0) (Nat.zero_le _)
  obtain ⟨c, hc⟩ := node_exists (P := cutLaw (1 / 4)) (T := T) _ (wit_reach_cut 1)
    ((by simp : (List.replicate 1 Disturbance.budgetCut).length ≤ 2).trans hT)
  obtain ⟨d, hd2⟩ := node_exists (P := cutLaw (1 / 4)) (T := T) _ (wit_reach_cut 2)
    (by simpa using hT)
  have hlo : nodeLevy id canonicalInstitutionalState (raiseRule 150 200) o.1 = 150 := by
    unfold nodeLevy; rw [ho]; exact (raise_levy hv 150 200 []).1 (viable_open hv)
  have hcl : ¬ NodeOpen id canonicalInstitutionalState (raiseRule 150 200) c.1 := by
    unfold NodeOpen; rw [hc]
    intro h
    have h1 := (viable_cons_iff hv [] Disturbance.budgetCut).2.1 h
    exact cut_fails (wit_reach_cut 0)
      (((raise_levy hv 150 200 []).1 (viable_open hv)).trans_lt (by norm_num)) h1
  refine ⟨o, c, d, ho, hc, hd2, hlo, hcl, ?_, fun n hn => ?_, par_of_cons (s := .budgetCut)
    (by rw [hd2, hc]; rfl), ?_⟩
  · exact (raise_levy hv 150 200 _).2 hcl
  · exact raise_reopens hv (fun h s hr _ => wit_le _ hr) hn hcl
  · unfold NodeOpen; rw [hd2]
    intro h
    have h1 := (viable_cons_iff hv [Disturbance.budgetCut] Disturbance.budgetCut).2.1 h
    exact cut_fails (f := fun _ _ => 150) (wit_reach_cut 1) (by norm_num) h1

/-- **Witness: the core's own households, with a levy that reacts.** Yearly
numbers with scarce compute at the start, curvature two, and a cut with
chance `1/4`. The levy costs 1.5% of output, and 2% after a failed repair. On
a tree of every length there is an equilibrium, and the milestone chain holds
at every node. One floor of capital serves all nodes of all trees, since no
two failures come in a row. `react_nodes` shows the failure and the reopening. -/
theorem react_witness : 0 < rent yearE.P yearE.P.K0 ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ ∀ (T : ℕ) [Fintype (RHist (cutLaw (1 / 4)) T)]
      [DecidableEq (RHist (cutLaw (1 / 4)) T)], ∃ d S a,
      CoreEquilibrium id canonicalInstitutionalState (raiseRule 150 200) (cutLaw (1 / 4)) T yearE
        (shareCost yearE (1 / 10000)) (fun _ => m * (23 / 25)) M d S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := institution_equilibrium yearE_plain
    (by rw [year_num.1]; norm_num) (fun _ => by norm_num [yearE]) (fun _ => by norm_num [yearE])
    (u := 1 / 10000) (by norm_num)
  refine ⟨yearE_rent, m, M, h1, by rwa [year_num.2] at h2, by rwa [year_num.2] at h3,
    fun T _ _ => ?_⟩
  have hv := canonical_institutional_viability
  obtain ⟨d, S, a, hc⟩ := h Disturbance id canonicalInstitutionalState (raiseRule 150 200)
    (cutLaw (1 / 4)) T hv (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _) fun n => by
      have hl : (nodeLevy id canonicalInstitutionalState (raiseRule 150 200) n.1 : ℝ) ≤ 200 := by
        exact_mod_cast raise_le _ _
      linarith
  refine ⟨d, S, a, hc.d_pos, hc.flat_eq, hc.best, hc.consumes, fun n => ⟨?_, (hc.band n).2⟩,
    hc.weights, hc.chain⟩
  have hf := lowK_ge (tr := reachTree (cutLaw (1 / 4)) T) (n := n) yearE_plain.δ_pos.le
    (by rw [year_num.1]; norm_num) h1 h2
    (raise_runBefore (lo := 150) (hi := 200) hv (fun h s hr _ => wit_le _ hr) n)
  rw [year_num.1, pow_one] at hf
  exact le_trans (by linarith) (hf.trans (hc.band n).1)

/-- **Witness: the flat levy at a share of output.** The same economy has an
equilibrium on a tree of every length with a flat levy of 150, though
failures then come in runs of any length. -/
theorem flat_witness (T : ℕ) [Fintype (RHist (cutLaw (1 / 4)) T)]
    [DecidableEq (RHist (cutLaw (1 / 4)) T)] : ∃ lo M d S a,
    CoreEquilibrium id canonicalInstitutionalState (fun _ _ => 150) (cutLaw (1 / 4)) T yearE
      (shareCost yearE (1 / 10000)) lo M d S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := institution_equilibrium yearE_plain
    (by rw [year_num.1]; norm_num) (fun _ => by norm_num [yearE]) (fun _ => by norm_num [yearE])
    (u := 1 / 10000) (by norm_num)
  exact ⟨_, M, h Disturbance id canonicalInstitutionalState (fun _ _ => 150)
    (cutLaw (1 / 4)) T canonical_institutional_viability (cutLaw_nonneg quarter0 quarter1)
    (cutLaw_sum _) fun n => by
      show ((150 : ℕ) : ℝ) * _ ≤ _
      norm_num⟩

/-- **NEGATIVE: at a fixed cost the flat levy fails, and the levy that reacts
does not.** There is one cost `c > 0` of a unit in goods for which both hold.
With the levy that goes from 150 to 200 after a failure, the yearly economy
has an equilibrium on a tree of every length. With the flat levy of 150 it
has none on any tree longer than `runBound`, whatever the utilities. The flat
levy is the cheaper one. It fails since it lets failures run on, and capital
cannot be rebuilt while financing is closed. -/
theorem fixed_cost_witness_NEGATIVE : ∃ c, 0 < c ∧
    (∀ (T : ℕ) [Fintype (RHist (cutLaw (1 / 4)) T)] [DecidableEq (RHist (cutLaw (1 / 4)) T)],
      ∃ lo M d S a, CoreEquilibrium id canonicalInstitutionalState (raiseRule 150 200)
        (cutLaw (1 / 4)) T yearE (goodsCost c) lo M d S a) ∧
    ∀ (T : ℕ) [Fintype (RHist (cutLaw (1 / 4)) T)],
      runBound yearE c (resTop yearE yearE.P.K0) < T →
      ∀ (ut : Fin 2 → ℝ → ℝ) (S : RHist (cutLaw (1 / 4)) T → ℝ)
        (a : Fin 2 → RHist (cutLaw (1 / 4)) T → ℝ),
        ¬ TreeEq (instTree id canonicalInstitutionalState (fun _ _ => 150) (cutLaw (1 / 4)) T
          yearE (goodsCost c) ut) S a := by
  have hv := canonical_institutional_viability
  have hδ1 : yearE.P.δ < 1 := by rw [year_num.1]; norm_num
  obtain ⟨m, M, h1, h2, h3, h⟩ := institution_goods yearE_plain hδ1
    (fun _ => by norm_num [yearE]) (fun _ => by norm_num [yearE])
  have hY : 0 < yearE.Y (m * (1 - yearE.P.δ) ^ 1) :=
    Y_pos year_tech (mul_pos h1 (pow_pos (by linarith) _))
  refine ⟨yearE.Y (m * (1 - yearE.P.δ) ^ 1) / 10000, by positivity, fun T _ _ => ?_,
    fun T _ hT ut S a => ?_⟩
  · exact ⟨_, M, h Disturbance id canonicalInstitutionalState (raiseRule 150 200)
      (cutLaw (1 / 4)) T _ 1 hv (cutLaw_nonneg quarter0 quarter1) (cutLaw_sum _) (by positivity)
      (raise_runBefore hv fun h s hr _ => wit_le _ hr) fun n => by
        have hl : (nodeLevy id canonicalInstitutionalState (raiseRule 150 200) n.1 : ℝ) ≤ 200 := by
          exact_mod_cast raise_le _ _
        nlinarith⟩
  · exact fixed_levy_NEGATIVE year_tech yearE_plain.δ_pos hv (by positivity)
      (s := Disturbance.budgetCut) (fun k => (wit_reach_cut (k + 1)).1) (fun _ => by norm_num)
      (fun k => cut_fails (f := fun _ _ => 150) (wit_reach_cut k) (by norm_num)) hT ut S a

end Yearly

end CompleteLoopRepairEquilibrium

#print axioms CompleteLoopRepairEquilibrium.econAt_util
#print axioms CompleteLoopRepairEquilibrium.core_of_solved
#print axioms CompleteLoopRepairEquilibrium.inst_data
#print axioms CompleteLoopRepairEquilibrium.institution_equilibrium
#print axioms CompleteLoopRepairEquilibrium.runBefore_le
#print axioms CompleteLoopRepairEquilibrium.lowK_ge
#print axioms CompleteLoopRepairEquilibrium.raise_runBefore_on
#print axioms CompleteLoopRepairEquilibrium.raise_runBefore
#print axioms CompleteLoopRepairEquilibrium.institution_goods
#print axioms CompleteLoopRepairEquilibrium.wit_reach_cut
#print axioms CompleteLoopRepairEquilibrium.cut_fails
#print axioms CompleteLoopRepairEquilibrium.wit_le
#print axioms CompleteLoopRepairEquilibrium.raise_le
#print axioms CompleteLoopRepairEquilibrium.year_tech
#print axioms CompleteLoopRepairEquilibrium.year_num
#print axioms CompleteLoopRepairEquilibrium.react_nodes
#print axioms CompleteLoopRepairEquilibrium.react_witness
#print axioms CompleteLoopRepairEquilibrium.flat_witness
#print axioms CompleteLoopRepairEquilibrium.fixed_cost_witness_NEGATIVE
