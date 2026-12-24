/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopRepairLedger
import CompleteLoopTreeProductionInfinite

/-!
# The milestone chain under real uncertainty, with no last date

**Status: PROVED.**

`CompleteLoopRepairEquilibrium` has the chain on trees of every finite
length. Here the tree has no last date. The households are the core's own,
with CRRA utility. They cannot borrow, and they plan for the chance that a
repair fails and closes financing.

## Results

- `InfiniteEquilibrium`: feasible plans that clear the market, positive
  consumption, plans that catch up with every feasible plan with positive
  consumption, convergent values, capital in its range, and the milestone
  chain at every node.
- `infinite_react` (**PROVED**): a levy that rises after a failure to cover
  the next shock. The conditions are on technology, patience, labour and the
  levy. Nothing is asked of how likely a failure is. Capital never falls below
  one floor, the same at every node.
- `infinite_tight` (**PROVED**): the levy that is one administration while
  financing is open and two after a failure leaves nothing over. The same
  equilibrium exists, the institution's stock never exceeds one
  administration, and goods balance at every node with the levy split into
  administration paid, the stock carried on and what a cut destroys. A surge in
  costs is left out.
- `infinite_bounded` (**PROVED**): the same for any levy rule under which no
  node has more than `k` closures behind it.
- `few_closures` (**PROVED**): the equilibrium behind it, for any output, rent
  and levy that meet the tree's conditions. `CompleteLoopRepairHours` uses it
  with chosen hours.
- `flat_ihyp` (**PROVED**): why the condition on the odds goes away. With one
  floor of capital, utility at the wage floor is bounded, so discounting alone
  makes it summable.
- `infinite_rare` (**PROVED**): any levy rule, when repairs fail rarely enough
  for `ClosureRare`. The equilibrium is that of `production_infinite`.
- `inst_chance`, `inst_ilevy` (**PROVED**): the law of shocks, the levy rule
  and the repairs meet the conditions of the infinite tree.

## Witnesses

- `often_witness`: curvature four, and a cut three dates out of four. The levy
  is the 100 units the institution uses, 1% of output, and 200 after a failure.
  The condition on the odds fails (`often_not_rare`), nothing is left over, and
  the equilibrium exists.
- `flat_infinite_witness`: curvature two, a cut with chance `1/4`, and a flat
  levy of 1.5%. Failures are rare enough. This levy leaves a surplus that piles
  up. `CompleteLoopRepairLedger.flat_NEGATIVE` shows that every flat levy does,
  or closes financing for good after one cut.

## NEGATIVE

- `fixed_cost_infinite_NEGATIVE`, `flat_goods_NEGATIVE`: the flat levy at a
  fixed cost of a unit in goods, however small. No feasible plans clear the
  market, whatever the chances and the utilities.
- For a levy rule that lets closures pile up, some condition on the odds is
  needed: see `CompleteLoopTreeProductionInfinite.closures_for_good_NEGATIVE`.
  Whether `ClosureRare` is the weakest one is **OPEN**.

## Remaining gaps

- **Every shock has a positive chance after every history.** On finite trees
  the set of possible shocks may change with the past. Here it may not. The
  chances themselves may still depend on the whole past.
- **The levy is a share of output.** The levy that reacts, at a fixed cost in
  goods, is proved on finite trees only (`institution_goods`).
- **Nothing in the economy changes the levy yet.** The rule is given. Votes
  are to set it.
- **Where the levy goes.** `infinite_react`, `infinite_bounded` and
  `infinite_rare` allow levies above what the institution uses. The surplus
  then stays in its budget until a cut destroys it. Only `infinite_tight` rules
  this out.
- **Compute capacity is free.** It is the same at every node, costs nothing and
  never wears out. Votes on investment, paid from the rent, are to close this.
- **Best means catching up**, among rival plans that always consume something.
- Curvature is above one, every household has some labour, and depreciation
  is strictly between zero and one.
- No trade in old claims at a closed node, as in `CompleteLoopRepairRisk`.
- Uniqueness is not claimed. The numbers are an example and are not fitted to
  data.
-/

namespace CompleteLoopRepairInfinite

open Finset Filter Topology
open InstitutionalAccessControl DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairEquilibrium CompleteLoopRepairLedger CompleteLoopTreeInf
  CompleteLoopTreeProductionInfinite
open CompleteLoopTreeRangeInfinite hiding lowK_ge Y_scale
open CompleteLoopTreeRange hiding run_floor
open CompleteLoopRepairEquilibrium (lowK_ge)

universe w'

/-! ## Histories without a last date -/

section Histories

variable {St : Type*}

/-- A history on the infinite tree as a list, newest shock first. -/
def ihl (n : IHist St) : List St := (List.ofFn n.2).reverse

theorem ihl_ich (n : IHist St) (s : St) : ihl (ich n s) = s :: ihl n := by
  unfold ihl ich
  simp only
  rw [List.ofFn_succ_last]
  simp

theorem reach_all {P : List St → St → ℝ} (hP : ∀ h s, 0 < P h s) : ∀ h, Reach P h
  | [] => trivial
  | _ :: h => ⟨hP h _, reach_all hP h⟩

/-- When every shock has a positive chance, the nodes of the infinite tree are
the histories the law can produce. -/
theorem infinite_follows {P : List St → St → ℝ} (hP : ∀ h s, 0 < P h s) :
    Follows (itree St) ihl P where
  root := fun n hn => List.length_eq_zero_iff.1 (by
    have h0 := (itree St).rank_root n hn
    unfold ihl
    rw [List.length_reverse, List.length_ofFn]
    exact h0)
  step := fun n m hm => by
    obtain ⟨s, rfl⟩ := ich_of_par hm
    exact ⟨s, ihl_ich m s⟩
  reach := fun n => reach_all hP _

variable [Fintype St] {e : St → Disturbance} {x0 : InstitutionalState} {f : LevyRule St}
  {P : List St → St → ℝ}

/-- **The law gives the chances on the infinite tree (PROVED)**, and the
chance that the next node is closed is at most `q` when the chance that the
next repair fails is. -/
theorem inst_chance (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) {q : ℝ} (hq : ∀ h, failChance e x0 f P h ≤ q) :
    IChance (fun n => switchAt e x0 f (ihl n)) (fun n => histProb P (ihl n)) q where
  p_pos := fun n => (histProb_pos_iff (fun h s => (hP h s).le) _).2 (reach_all hP _)
  p_root := fun h => by simp [ihl, histProb]
  p_sum := fun n => by simp only [ihl_ich]; exact histProb_sum hP1 _
  close := fun n => by
    classical
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hq (ihl n))
      (histProb_nonneg (fun h s => (hP h s).le) (ihl n)))
    rw [failChance_eq, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [ihl_ich]
    have h1 : switchAt e x0 f (s :: ihl n) = 1 ↔ Covered e x0 f (ihl n) s := by
      unfold switchAt
      rw [← (viable_cons_iff hx0 (ihl n) s).2]
      split_ifs with h <;> simp [h]
    by_cases hc : Covered e x0 f (ihl n) s
    · rw [ite_eq_left (h1.2 hc)]; simp [hc]
    · rw [ite_eq_right (mt h1.1 hc)]
      simp [hc, histProb]

end Histories

/-! ## The equilibrium without a last date, with the institution in it -/

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]

section Main

variable {St : Type*} [Fintype St] (e : St → Disturbance) (x0 : InstitutionalState)
  (f : LevyRule St) (P : List St → St → ℝ)

/-- **The economy with the institution in it, without a last date.** The
core's own households, with CRRA utility. -/
noncomputable def instInf (E : Econ I κ J) (w : ℝ → ℝ) : TreeEcon (IHist St) I :=
  instOn (itree St) ihl e x0 f P E w fun j => crraE (E.σ j)

/-- **The core's own equilibrium without a last date.** Plans are feasible
and clear the market. Every household always consumes something. Its plan
catches up with every feasible plan that does so too, and has a convergent
value. Capital at each node is between `lo n` and `M`. The milestone chain
holds at every node. -/
structure InfiniteEquilibrium (E : Econ I κ J) (w : ℝ → ℝ) (lo : IHist St → ℝ) (M : ℝ)
    (S : IHist St → ℝ) (a : I → IHist St → ℝ) : Prop where
  plans : Plans (instInf e x0 f P E w) S a
  consumes : ∀ j n, 0 < cnsA (instInf e x0 f P E w) S j (a j) n
  best : ∀ j b, Feasible (instInf e x0 f P E w) S j b →
    (∀ n, 0 < cnsA (instInf e x0 f P E w) S j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      valN (instInf e x0 f P E w) S j b N ≤ valN (instInf e x0 f P E w) S j (a j) N + ε
  value : ∀ j, ∃ v, Tendsto (fun N => valN (instInf e x0 f P E w) S j (a j) N) atTop (𝓝 v)
  band : ∀ n, lo n ≤ Kof (instInf e x0 f P E w) S n ∧ Kof (instInf e x0 f P E w) S n ≤ M
  chain : ∀ n, EconOn (itree St) ihl e x0 f P E w (fun j => crraE (E.σ j)) S a n ∧
    EventOn (itree St) ihl e x0 f P n ∧
    (FinancingOpen (stateAt e x0 f (ihl n)) ↔ InstAt x0 (stateAt e x0 f (ihl n))) ∧
    (¬ FinancingOpen (stateAt e x0 f (ihl n)) →
      ClosedOn (itree St) ihl e x0 f P E w (fun j => crraE (E.σ j)) S a n)

variable {e x0 f P}

omit [DecidableEq J] [Fintype St] in
/-- A levy that costs at most the share `lbar` of output meets the
conditions on the infinite tree. -/
theorem inst_ilevy {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar) {u : ℝ} (hu : 0 ≤ u)
    (hlev : ∀ h, levyAt e x0 f h * u ≤ lbar) :
    ILevy E lbar (fun (n : IHist St) K => levyAt e x0 f (ihl n) * shareCost E u K)
      (fun n => switchAt e x0 f (ihl n)) := by
  have hY : ∀ {K}, 0 < K → 0 < E.Y K := fun hK => Y_pos (.of_plain H) hK
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n K hK => ?_, fun n K hK => ?_⟩
  · unfold switchAt; split_ifs <;> norm_num
  · unfold switchAt; split_ifs <;> norm_num
  · exact continuousOn_const.mul (continuousOn_const.mul H.toPrim.Y_cont)
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu (hY hK).le)
  · show levyAt e x0 f (ihl n) * (u * E.Y K) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hlev _) (hY hK).le

end Main

/-! ## Few closures in a row, in place of rare closures -/

section Bounded

variable {St : Type*} [Fintype St] {E : Econ I κ J} {lbar m M : ℝ} {rn : ℝ → ℝ}
  {tx : IHist St → ℝ → ℝ} {kap p : IHist St → ℝ} {q : ℝ}

omit [DecidableEq J] in
/-- **The conditions for no last date, with one floor (PROVED).** Nothing is
asked of the odds of a closure. The floor `m` is the same at every node, so
utility at the wage floor is bounded and discounting alone makes it summable.
The proof reads the conditions off the economy that never closes, since the
switch enters them only through its own two bounds. -/
theorem flat_ihyp (pr : Prim E lbar) (r : RentHyp E rn) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j)
    (hσ : ∀ j, 1 < E.σ j) (hm : 0 < m) (hmK : m ≤ E.P.K0) (H : IChance kap p q)
    (hL : ILevy E lbar tx kap) :
    IHyp (prodTree E rn (itree St) tx kap p (fun j => crraE (E.σ j)))
      (lowK E (itree St) (fun _ => 1) m) (fun _ => M) (wageLow E lbar m fun _ => 1)
      (topU E.σ) := by
  have h1 : IChance (fun _ => 1) p 0 := ⟨H.p_pos, H.p_root, H.p_sum, fun n => by simp⟩
  have h2 : ILevy E lbar tx fun _ => 1 :=
    ⟨fun _ => zero_le_one, fun _ => le_rfl, hL.tx_cont, hL.tx_nonneg, hL.tx_le⟩
  have hrare : ClosureRare E 0 := fun j => by
    have hG : 1 ≤ (1 - E.P.δ) ^ (1 - E.σ j) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith [pr.δ_nonneg])
        (by linarith [hσ j])
    have h3 : (0 : ℝ) * (1 - E.P.δ) ^ (1 - E.σ j) + (1 - 0) / (1 - E.P.δ) ^ (1 - E.σ j) ≤ 1 := by
      rw [zero_mul, zero_add, sub_zero]; exact div_le_one_of_le₀ hG (by linarith)
    calc _ ≤ E.P.β j * 1 := mul_le_mul_of_nonneg_left h3 (pr.reg.β_pos j).le
      _ < 1 := by rw [mul_one]; exact pr.β_lt_one j
  have h := prod_ihyp (M := M) pr r hδ1 hℓ hσ hm hmK h1 h2 le_rfl zero_le_one hrare
  exact { h with κ_nonneg := hL.kap_nonneg, κ_le := hL.kap_le }

omit [DecidableEq J] [Fintype St] in
/-- With at most `k` closures behind any node, the floor that counts closures
is never below the one floor `m (1 - δ) ^ k`. -/
theorem flat_floor (pr : Prim E lbar) (hδ1 : E.P.δ < 1) (hm : 0 < m) {k : ℕ} {n : IHist St}
    (hk : runBefore (itree St) kap n ≤ k) :
    lowK E (itree St) (fun _ => 1) (m * (1 - E.P.δ) ^ k) n ≤ lowK E (itree St) kap m n := by
  have hq0 : 0 ≤ 1 - E.P.δ := by linarith
  have hq1 : 1 - E.P.δ ≤ 1 := by linarith [pr.δ_nonneg]
  unfold lowK floorAt
  unfold runBefore at hk
  rcases hp : (itree St).par n with _ | i
  · exact le_rfl
  · rw [hp] at hk
    have h1 := pow_le_pow_of_le_one hq0 hq1 hk
    have h2 := pow_le_one₀ (n := run (itree St) (fun _ => (1 : ℝ)) i) hq0 hq1
    have h3 := mul_nonneg hm.le (pow_nonneg hq0 k)
    calc _ ≤ m * (1 - E.P.δ) ^ k * 1 := mul_le_mul_of_nonneg_left h2 h3
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h1 hm.le

end Bounded

/-- On a tree that never closes there is no run of closures. -/
theorem runBefore_open {Nd : Type*} (tr : CompleteLoopTree.Tree Nd) (n : Nd) :
    runBefore tr (fun _ => 1) n = 0 := by
  classical
  refine Tree.induction tr (fun n => runBefore tr (fun _ => 1) n = 0) (fun n hn => ?_)
    (fun n i hni ih => ?_) n
  · unfold runBefore; rw [hn]
  · have h1 : runBefore tr (fun _ => 1) n = run tr (fun _ => 1) i := by unfold runBefore; rw [hni]
    rw [h1, run_eq, ite_eq_left rfl, ih]

section Exists

variable {St : Type*} [Fintype St] {e : St → Disturbance} {x0 : InstitutionalState}
  {f : LevyRule St} {P : List St → St → ℝ} {E : Econ I κ J} {lbar : ℝ}

/-- Plans on the infinite tree with positive floors carry the chain at every
node. -/
theorem infinite_of (H : Plain E lbar) (hx0 : InstitutionalViability x0)
    (hP : ∀ h s, 0 < P h s) {u : ℝ} (hu : 0 ≤ u) (hlev : ∀ h, levyAt e x0 f h * u ≤ lbar)
    {lo : IHist St → ℝ} {M : ℝ} (hlo : ∀ n, 0 < lo n) {S : IHist St → ℝ} {a : I → IHist St → ℝ}
    (hpl : Plans (instInf e x0 f P E (shareCost E u)) S a)
    (hc : ∀ j n, 0 < cnsA (instInf e x0 f P E (shareCost E u)) S j (a j) n)
    (hbest : ∀ j b, Feasible (instInf e x0 f P E (shareCost E u)) S j b →
      (∀ n, 0 < cnsA (instInf e x0 f P E (shareCost E u)) S j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
        valN (instInf e x0 f P E (shareCost E u)) S j b N
          ≤ valN (instInf e x0 f P E (shareCost E u)) S j (a j) N + ε)
    (hv : ∀ j, ∃ v, Tendsto (fun N => valN (instInf e x0 f P E (shareCost E u)) S j (a j) N)
      atTop (𝓝 v))
    (hb : ∀ n, Kof (instInf e x0 f P E (shareCost E u)) S n ∈ Set.Icc (lo n) M) :
    InfiniteEquilibrium e x0 f P E (shareCost E u) lo M S a := by
  have hT : Tech E := .of_plain H
  exact ⟨hpl, hc, hbest, hv, hb, fun n => chain_on (infinite_follows hP) hT hx0
    (shareCost_ok hT hu) hpl (hlo n) (hb n).1
    ((share_covers_iff hT (hlo n)).2 (by linarith [hlev (ihl n), H.levy]))⟩

end Exists

omit [DecidableEq J] in
/-- **The equilibrium with no last date, when closures cannot pile up
(PROVED).** It holds for any output with the core's conditions, any rent that
meets `RentHyp`, and any levy in goods. If no node has more than `k` closures
behind it, capital never falls below `m (1 - δ) ^ k`. Nothing is asked of how
likely a closure is: `q` may be any number. -/
theorem few_closures [Nonempty I] {E : Econ I κ J} {lbar : ℝ} {rn : ℝ → ℝ} (p : Prim E lbar)
    (r : RentHyp E rn) (hδ : 0 < E.P.δ) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j)
    (hσ : ∀ j, 1 < E.σ j) (h0 : Tendsto (fun K => E.Y K / K) (𝓝[>] 0) atTop)
    (hinf : Tendsto (fun K => E.Y K / K) atTop (𝓝 0)) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (tx : IHist St → ℝ → ℝ)
        (kap pr : IHist St → ℝ) (q : ℝ) (k : ℕ), IChance kap pr q → ILevy E lbar tx kap →
        (∀ n, runBefore (itree St) kap n ≤ k) →
        ∃ S a, Plans (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S a ∧
          (∀ j n, 0 < cnsA (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S j (a j) n) ∧
          (∀ j b, Feasible (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S j b →
            (∀ n, 0 < cnsA (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S j b n) →
            ∀ ε > 0, ∀ᶠ N in atTop,
              valN (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S j b N
                ≤ valN (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S j (a j) N + ε) ∧
          (∀ j, ∃ v, Tendsto (fun N =>
            valN (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S j (a j) N)
              atTop (𝓝 v)) ∧
          ∀ n, Kof (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) S n
            ∈ Set.Icc (m * (1 - E.P.δ) ^ k) M := by
  classical
  obtain ⟨m, M, h1, h2, h3, h⟩ := tree_from_primitives.{w'} p r hδ hδ1 hℓ hσ h0 hinf
  refine ⟨m, M, h1, h2, h3, fun St _ _ _ tx kap pr q k hch hL hk => ?_⟩
  have hd : 0 < 1 - E.P.δ := by linarith
  have hm' : 0 < m * (1 - E.P.δ) ^ k := mul_pos h1 (pow_pos hd k)
  have hmK : m * (1 - E.P.δ) ^ k ≤ E.P.K0 := by
    have := pow_le_one₀ (n := k) hd.le (by linarith : 1 - E.P.δ ≤ 1)
    nlinarith
  have hI := flat_ihyp (M := M) p r hδ1 hℓ hσ hm' hmK hch hL
  choose d hd0 hdd Sp a hE hband hrest using fun T : ℕ => h (Hist St T) (histTree St T) _ _ _
    (cut_data hch hL T) (1 / ((T : ℝ) + 1)) (by positivity)
  have hdt : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun T => (hd0 T).le) hdd
  have hFE : ∀ T, FinEq (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) T (d T)
      (Sp T) (a T) := fun T => by
    refine ⟨?_, ?_, (hE T).clear⟩
    · rw [trunc_prod T (hd0 T)]; exact (hE T).feas
    · rw [trunc_prod T (hd0 T)]; exact (hE T).best
  have hBd : ∀ T n, Kof (trunc (prodTree E rn (itree St) tx kap pr fun j => crraE (E.σ j)) T (d T))
      (Sp T) n ∈ Set.Icc (lowK E (itree St) (fun _ => 1) (m * (1 - E.P.δ) ^ k) (emb T n)) M :=
    fun T n => by
      rw [trunc_prod T (hd0 T)]
      refine ⟨le_trans ?_ (hband T n).1, (hband T n).2⟩
      rw [show lowK E (histTree St T) (fun n => kap (emb T n)) m n = _ from lowK_emb kap T n]
      exact flat_floor p hδ1 h1 (hk _)
  obtain ⟨as, hK, hF, hfl, hC, hV⟩ := infinite_tree_equilibrium hI hd0 hdt hFE hBd
  refine ⟨Xstar as, as, ⟨hF, fun _ => rfl⟩, fun j n => (εf_pos hI j n).trans_le (hfl j n), hC, hV,
    fun n => ⟨?_, (hK n).2⟩⟩
  have h4 := lowK_ge (E := E) (tr := itree St) (kap := fun _ => 1) (n := n) (k := 0) hδ.le
    hδ1 hm' hmK (runBefore_open _ n).le
  rw [pow_zero, mul_one] at h4
  exact h4.trans (hK n).1

/-- The chance of a failure is at most one. -/
theorem fail_le_one {St : Type*} [Fintype St] {e : St → Disturbance} {x0 : InstitutionalState}
    {f : LevyRule St} {P : List St → St → ℝ} (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (h : List St) : failChance e x0 f P h ≤ 1 := by
  classical
  rw [failChance_eq, ← hP1 h]
  exact sum_le_sum fun s _ => by split_ifs; exacts [(hP h s).le, le_rfl]

/-- **The milestone chain with no last date, when closures cannot pile up
(PROVED).** The conditions are on technology, patience, labour and the levy
rule. One `m` and one `M` serve every institution that starts viable, every
finite set of shocks, every law that gives each shock a positive chance after
every history, and every levy rule that costs at most the share `lbar` of
output. If no node has more than `k` closures behind it, there is an
equilibrium without a last date, capital never falls below `m (1 - δ) ^ k`,
and the chain holds at every node. Nothing is asked of how likely a closure
is. -/
theorem infinite_bounded [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) {u : ℝ} (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (f : LevyRule St) (P : List St → St → ℝ) (k : ℕ),
        InstitutionalViability x0 → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        (∀ h, levyAt e x0 f h * u ≤ lbar) →
        (∀ n, runBefore (itree St) (fun n => switchAt e x0 f (ihl n)) n ≤ k) →
        ∃ S a, InfiniteEquilibrium e x0 f P E (shareCost E u) (fun _ => m * (1 - E.P.δ) ^ k)
          M S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := few_closures.{w'} H.toPrim (rent_hyp H) H.δ_pos hδ1 hℓ hσ
    (by rw [H.out]; exact outR_ratio_zero H.reg H.shares)
    (by rw [H.out]; exact outR_ratio_inf H.reg H.shares)
  refine ⟨m, M, h1, h2, h3, fun St _ _ _ e x0 f P k hx0 hP hP1 hlev hk => ?_⟩
  obtain ⟨S, a, hpl, hc, hbest, hv, hb⟩ := h St _ _ _ 1 k
    (inst_chance (f := f) hx0 hP hP1 (fail_le_one hP hP1))
    (inst_ilevy (e := e) (x0 := x0) (f := f) H hu hlev) hk
  exact ⟨S, a, infinite_of H hx0 hP hu hlev
    (fun _ => mul_pos h1 (pow_pos (by linarith) k)) hpl hc hbest hv hb⟩

/-- **A levy that reacts to a failure needs no condition on the odds
(PROVED).** When the levy after a failure covers the next shock, whatever it
is, no two closures come in a row. So the chain holds with no last date for
every law that gives each shock a positive chance, however likely a failure
is, and capital never falls below `m (1 - δ)`. -/
theorem infinite_react [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) {u : ℝ} (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (P : List St → St → ℝ) (lo hi : ℕ),
        InstitutionalViability x0 → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        lo * u ≤ lbar → hi * u ≤ lbar →
        (∀ h s, ¬ FinancingOpen (stateAt e x0 (raiseRule lo hi) h) →
          repairCost (stateAt e x0 (raiseRule lo hi) h) (e s) ≤ hi) →
        ∃ S a, InfiniteEquilibrium e x0 (raiseRule lo hi) P E (shareCost E u)
          (fun _ => m * (1 - E.P.δ)) M S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := infinite_bounded.{w'} H hδ1 hℓ hσ hu
  refine ⟨m, M, h1, h2, h3, fun St _ _ _ e x0 P lo hi hx0 hP hP1 hlo hhi hcost => ?_⟩
  have hr := h St e x0 (raiseRule lo hi) P 1 hx0 hP hP1 (fun h => by
      unfold levyAt raiseRule; split_ifs <;> assumption)
    (raise_runBefore_on (infinite_follows hP) hx0 fun h s _ => hcost h s)
  simpa only [pow_one] using hr

/-- **The chain with no last date and nothing left over (PROVED).** The levy is
one administration while financing is open and two after a failure
(`tightRule`). The administrative costs are any, the first stock is one
administration, and the shocks are any but a surge in costs. The equilibrium
of `infinite_react` exists, however likely a failure is. The institution's
stock is one administration while financing is open and zero after a failure,
so nothing piles up. Goods balance at every node with the levy split into
administration paid, the stock carried on and what a cut destroys. -/
theorem infinite_tight [Nonempty I] {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar)
    (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j) (hσ : ∀ j, 1 < E.σ j) {u : ℝ} (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (St : Type w') [Fintype St] [DecidableEq St] [Nonempty St] (e : St → Disturbance)
        (x0 : InstitutionalState) (P : List St → St → ℝ),
        InstitutionalViability x0 → x0.budget ≤ adminCost x0 →
        (∀ s, e s ≠ Disturbance.costSurge) → (∀ h s, 0 < P h s) → (∀ h, ∑ s, P h s = 1) →
        2 * adminCost x0 * u ≤ lbar →
        ∃ S a, InfiniteEquilibrium e x0 (tightRule x0) P E (shareCost E u)
            (fun _ => m * (1 - E.P.δ)) M S a ∧
          (∀ h, (FinancingOpen (stateAt e x0 (tightRule x0) h) →
              (stateAt e x0 (tightRule x0) h).budget = adminCost x0) ∧
            (¬ FinancingOpen (stateAt e x0 (tightRule x0) h) →
              (stateAt e x0 (tightRule x0) h).budget = 0)) ∧
          ∀ n i, (itree St).par i = some n → SplitOn (itree St) ihl e x0 (tightRule x0) P E
            (shareCost E u) (fun j => crraE (E.σ j)) S a n i := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := infinite_react.{w'} H hδ1 hℓ hσ hu
  refine ⟨m, M, h1, h2, h3, fun St _ _ _ e x0 P hx0 hb hs hP hP1 hlev => ?_⟩
  have ht := tight_stock hx0 hb hs
  have h0 : 0 ≤ (adminCost x0 : ℝ) * u := mul_nonneg (Nat.cast_nonneg _) hu
  obtain ⟨S, a, hE⟩ := h St e x0 P (adminCost x0) (2 * adminCost x0) hx0 hP hP1 (by linarith)
    (by push_cast; exact hlev) fun h s hc => ((ht h).2.2.2 s).2 hc
  exact ⟨S, a, hE, fun h => ⟨(ht h).2.1, (ht h).2.2.1⟩, fun n i hp =>
    split_goods_on (infinite_follows hP) (.of_plain H) hE.plans hp
      ((mul_pos h1 (by linarith)).trans_le (hE.band n).1)⟩

/-- **Any levy rule, when closures are rare (PROVED).** Here closures may
pile up. It is enough that a repair fails with chance at most `q` after every
history, with `q` small enough for `ClosureRare`. The equilibrium is that of
`production_infinite`. -/
theorem infinite_rare [Nonempty I] {St : Type*} [Fintype St] [DecidableEq St] [Nonempty St]
    {E : Econ I κ J} {lbar : ℝ} (H : Plain E lbar) (hδ1 : E.P.δ < 1) (hℓ : ∀ j, 0 < E.ℓ j)
    (hσ : ∀ j, 1 < E.σ j) {u : ℝ} (hu : 0 ≤ u) :
    ∃ m M, 0 < m ∧ m ≤ E.P.K0 ∧ E.P.K0 ≤ M ∧
      ∀ (e : St → Disturbance) (x0 : InstitutionalState) (f : LevyRule St)
        (P : List St → St → ℝ) (q : ℝ), InstitutionalViability x0 → (∀ h s, 0 < P h s) →
        (∀ h, ∑ s, P h s = 1) → (∀ h, levyAt e x0 f h * u ≤ lbar) →
        (∀ h, failChance e x0 f P h ≤ q) → 0 ≤ q → q ≤ 1 → ClosureRare E q →
        ∃ S a, InfiniteEquilibrium e x0 f P E (shareCost E u)
          (lowK E (itree St) (fun n => switchAt e x0 f (ihl n)) m) M S a := by
  obtain ⟨m, M, h1, h2, h3, h⟩ := production_infinite (S := St) H hδ1 hℓ hσ
  refine ⟨m, M, h1, h2, h3, fun e x0 f P q hx0 hP hP1 hlev hq hq0 hq1 hrare => ?_⟩
  obtain ⟨a, hK, hF, hpos, hC, hV, -⟩ := h _ _ _ q (inst_chance hx0 hP hP1 hq)
    (inst_ilevy (e := e) (x0 := x0) (f := f) H hu hlev) hq0 hq1 hrare
  refine ⟨Xstar a, a, infinite_of H hx0 hP hu hlev (lowK_pos H.toPrim hδ1 h1) ⟨hF, fun _ => rfl⟩
    hpos (fun j b hb hbpos ε hε => ?_) (fun j => ?_) hK⟩
  · filter_upwards [hC j b hb hbpos ε hε] with N hN
    rwa [← valN_eq_valC hbpos, ← valN_eq_valC (hpos j)] at hN
  · obtain ⟨v, hv⟩ := hV j
    exact ⟨v, hv.congr fun N => (valN_eq_valC (hpos j) N).symm⟩

/-! ## A fixed cost in goods -/

/-- The history on which shock `s` comes `k` times. -/
def again {St : Type*} (s : St) : ℕ → IHist St
  | 0 => ⟨0, Fin.elim0⟩
  | k + 1 => ich (again s k) s

theorem ihl_again {St : Type*} (s : St) : ∀ k, ihl (again s k) = List.replicate k s
  | 0 => rfl
  | k + 1 => by
      show ihl (ich (again s k) s) = _
      rw [ihl_ich, ihl_again s k]; rfl

/-- **NEGATIVE: a fixed cost and a levy that never covers the worst shock.**
Suppose a unit of funding costs `c > 0` goods, some levy is always set, and
one shock is never covered when it keeps coming. Then on the infinite tree
there are not even feasible plans that clear the market, whatever the chances
and the utilities, and however small `c` is. Drops the cost as a share of
output. -/
theorem fixed_cost_infinite_NEGATIVE {St : Type*} {e : St → Disturbance}
    {x0 : InstitutionalState} {f : LevyRule St} {P : List St → St → ℝ} {E : Econ I κ J}
    (H : Tech E) (hδ : 0 < E.P.δ) (hx0 : InstitutionalViability x0) {c : ℝ} (hc : 0 < c) {s : St}
    (hlev : ∀ k, 1 ≤ levyAt e x0 f (List.replicate k s))
    (hfail : ∀ k, ¬ Covered e x0 f (List.replicate k s) s) (ut : I → ℝ → ℝ) (S : IHist St → ℝ)
    (a : I → IHist St → ℝ) :
    ¬ Plans (instOn (itree St) ihl e x0 f P E (goodsCost c) ut) S a := by
  intro h
  have hrun : ∀ k, ClosedRun (itree St) (fun n => switchAt e x0 f (ihl n)) (again s 1) k
      (again s (k + 1)) := by
    intro k
    induction k with
    | zero => exact .start
    | succ k ih =>
      refine ih.step (ite_eq_right ?_) (ipar_ich _ s)
      rw [ihl_again]
      exact fun ho => hfail k ((viable_cons_iff hx0 _ s).2.1 ho)
  set Kb := Kof (instOn (itree St) ihl e x0 f P E (goodsCost c) ut) S (again s 1) with hKb
  have hKb0 : 0 ≤ Kb := Kof_nonneg (T := instOn (itree St) ihl e x0 f P E (goodsCost c) ut)
    H.reg.K0_pos.le h _
  refine fixed_cost_NEGATIVE H hδ (rent_share H) hc (by linarith : 0 < Kb + 1) le_rfl
    (hrun _) (by linarith : Kb ≤ Kb + 1) (fun K => ?_) h
  have h1 : (1 : ℝ) ≤ levyAt e x0 f (ihl (again s (runBound E c (Kb + 1) + 1))) := by
    rw [ihl_again]; exact_mod_cast hlev _
  show c ≤ levyAt e x0 f _ * c
  nlinarith

/-! ## Witnesses -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopTreeRangeInfiniteWitness

/-- After any history of cuts and quiet dates the administrative cost is 100. -/
theorem bool_cost (f : LevyRule Bool) :
    ∀ h, adminCost (stateAt shock canonicalInstitutionalState f h) = 100
  | [] => rfl
  | s :: h => by
      show adminCost (riskStep _ _ _ _) = 100
      rw [adminCost_riskStep, adminCost_disturbed, bool_cost f h, ite_eq_right]
      cases s <;> decide

/-- A cut costs 200, whatever came before. -/
theorem bool_cut (f : LevyRule Bool) (h : List Bool) :
    repairCost (stateAt shock canonicalInstitutionalState f h) (shock true) = 200 := by
  show 2 * adminCost (stateAt shock canonicalInstitutionalState f h) - 0 = 200
  rw [bool_cost]

/-- Every shock costs at most 200. -/
theorem bool_le (f : LevyRule Bool) (h : List Bool) (s : Bool) :
    repairCost (stateAt shock canonicalInstitutionalState f h) (shock s) ≤ 200 := by
  cases s
  · show 2 * adminCost (stateAt shock canonicalInstitutionalState f h) - _ ≤ 200
    rw [bool_cost]; omega
  · rw [bool_cut]

/-- Cuts three dates out of four. -/
noncomputable def oftenP (_ : List Bool) (b : Bool) : ℝ := if b then 3 / 4 else 1 / 4

theorem steep_plain : Plain steepE (1 / 50) :=
  { yearE_plain with
    σ_pos := fun _ => by norm_num [steepE]
    σ_ne_one := fun _ => by norm_num [steepE] }

/-- The condition on the odds fails when cuts come three dates out of four
and curvature is four. -/
theorem often_not_rare : ¬ ClosureRare steepE (3 / 4) := fun h => by
  have h0 := h 0
  have e : (1 - steepE.P.δ) ^ (1 - steepE.σ 0) = (25 / 23) ^ 3 := by
    show (1 - 2 / 25 : ℝ) ^ (1 - (4 : ℝ)) = _
    rw [show (1 : ℝ) - 4 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [e] at h0
  norm_num [steepE, yearE, scarceP, ordP] at h0

/-- **Witness: frequent failures, no last date, nothing left over (PROVED).**
Yearly numbers, curvature four, and a cut three dates out of four. The
institution uses 100 units a date. The levy is 100 units, 1% of output, and
200 after a failed repair. A cut on an open date always closes financing, and
the date after a closure is always open. The condition on the odds fails here
(`often_not_rare`). The equilibrium with no last date exists all the same, with
the chain at every node and one floor of capital. The stock never exceeds one
date's administration, and goods balance with the levy split by use. -/
theorem often_witness :
    ¬ ClosureRare steepE (3 / 4) ∧
    (∀ h, (FinancingOpen (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h) →
        ¬ FinancingOpen (stateAt shock canonicalInstitutionalState (raiseRule 100 200) (true :: h))) ∧
      (¬ FinancingOpen (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h) →
        ∀ s, FinancingOpen
          (stateAt shock canonicalInstitutionalState (raiseRule 100 200) (s :: h)))) ∧
    ∃ m M, 0 < m ∧ m ≤ 64 ∧ 64 ≤ M ∧ ∃ S a,
      InfiniteEquilibrium shock canonicalInstitutionalState (raiseRule 100 200) oftenP steepE
        (shareCost steepE (1 / 10000)) (fun _ => m * (1 - steepE.P.δ)) M S a ∧
      (∀ h, (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h).budget ≤ 100) ∧
      ∀ n i, (itree Bool).par i = some n → SplitOn (itree Bool) ihl shock
        canonicalInstitutionalState (raiseRule 100 200) oftenP steepE
        (shareCost steepE (1 / 10000)) (fun j => crraE (steepE.σ j)) S a n i := by
  have hv := canonical_institutional_viability
  refine ⟨often_not_rare, fun h => ⟨fun ho hx => ?_, fun hc s => (viable_cons_iff hv _ s).2.2 ?_⟩,
    ?_⟩
  · have h1 : repairCost (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h)
        (shock true) ≤ raiseRule 100 200 h _ := (viable_cons_iff hv h true).2.1 hx
    rw [bool_cut, (raise_levy hv 100 200 h).1 ho] at h1
    omega
  · unfold Covered
    rw [(raise_levy hv 100 200 _).2 hc]
    exact bool_le _ _ s
  · obtain ⟨m, M, h1, h2, h3, h⟩ := infinite_tight steep_plain
      (by norm_num [steepE, yearE, scarceP, ordP]) (fun _ => by norm_num [steepE, yearE])
      (fun _ => by norm_num [steepE]) (u := 1 / 10000) (by norm_num)
    obtain ⟨S, a, hE, hst, hsp⟩ := h Bool shock canonicalInstitutionalState oftenP hv
      canonical_tight.1 (fun s => by cases s <;> decide)
      (fun _ b => by cases b <;> norm_num [oftenP]) (fun _ => by norm_num [oftenP])
      (by rw [canonical_tight.2]; norm_num)
    refine ⟨m, M, h1, h2, h3, S, a, hE, fun h => ?_, hsp⟩
    by_cases ho : FinancingOpen (stateAt shock canonicalInstitutionalState (raiseRule 100 200) h)
    · exact ((hst h).1 ho).le
    · exact ((hst h).2 ho).le.trans (Nat.zero_le _)

/-- **Witness: a flat levy, when cuts are rare (PROVED).** Curvature two, a cut
with chance `1/4`, and a flat levy of 1.5% of output. Failures can come in
runs of any length. They are rare enough, so the equilibrium with no last
date exists. -/
theorem flat_infinite_witness : ∃ lo M S a,
    InfiniteEquilibrium shock canonicalInstitutionalState flatLevy cutP yearE
      (shareCost yearE (1 / 10000)) lo M S a := by
  have hv := canonical_institutional_viability
  obtain ⟨m, M, h1, h2, h3, h⟩ := infinite_rare (St := Bool) yearE_plain
    (by norm_num [yearE, scarceP, ordP]) (fun _ => by norm_num [yearE])
    (fun _ => by norm_num [yearE]) (u := 1 / 10000) (by norm_num)
  have hq : ∀ h, Covered shock canonicalInstitutionalState flatLevy h false := fun h => by
    show 2 * adminCost (stI h) - (stI h).budget ≤ 150
    obtain ⟨h4, h5⟩ := stI_inv h
    omega
  exact ⟨_, M, h shock canonicalInstitutionalState flatLevy cutP (1 / 4) hv
    (fun _ b => by cases b <;> norm_num [cutP]) (fun _ => by norm_num [cutP])
    (fun h => by show ((150 : ℕ) : ℝ) * _ ≤ _; norm_num) (fun h => by
      rw [failChance_eq, Fintype.sum_bool, ite_eq_left (hq h)]
      split_ifs <;> norm_num [cutP]) (by norm_num) (by norm_num) year_rare⟩

/-- **NEGATIVE: the flat levy at a fixed cost.** The economy of
`flat_infinite_witness` with one change: a unit of funding costs `c > 0`
goods, not a share of output. No feasible plans clear the market. -/
theorem flat_goods_NEGATIVE {c : ℝ} (hc : 0 < c) (ut : Fin 2 → ℝ → ℝ) (S : IHist Bool → ℝ)
    (a : Fin 2 → IHist Bool → ℝ) :
    ¬ Plans (instOn (itree Bool) ihl shock canonicalInstitutionalState flatLevy cutP yearE
      (goodsCost c) ut) S a :=
  fixed_cost_infinite_NEGATIVE year_tech yearE_plain.δ_pos canonical_institutional_viability hc
    (s := true) (fun _ => by show 1 ≤ 150; norm_num) (fun k hk => by
      have h1 : repairCost (stateAt shock canonicalInstitutionalState flatLevy
        (List.replicate k true)) (shock true) ≤ 150 := hk
      rw [bool_cut] at h1
      omega) ut S a

end Witness

end CompleteLoopRepairInfinite

#print axioms CompleteLoopRepairInfinite.ihl_ich
#print axioms CompleteLoopRepairInfinite.reach_all
#print axioms CompleteLoopRepairInfinite.infinite_follows
#print axioms CompleteLoopRepairInfinite.inst_chance
#print axioms CompleteLoopRepairInfinite.inst_ilevy
#print axioms CompleteLoopRepairInfinite.flat_ihyp
#print axioms CompleteLoopRepairInfinite.flat_floor
#print axioms CompleteLoopRepairInfinite.runBefore_open
#print axioms CompleteLoopRepairInfinite.infinite_of
#print axioms CompleteLoopRepairInfinite.few_closures
#print axioms CompleteLoopRepairInfinite.fail_le_one
#print axioms CompleteLoopRepairInfinite.infinite_bounded
#print axioms CompleteLoopRepairInfinite.infinite_react
#print axioms CompleteLoopRepairInfinite.infinite_tight
#print axioms CompleteLoopRepairInfinite.infinite_rare
#print axioms CompleteLoopRepairInfinite.ihl_again
#print axioms CompleteLoopRepairInfinite.fixed_cost_infinite_NEGATIVE
#print axioms CompleteLoopRepairInfinite.bool_cost
#print axioms CompleteLoopRepairInfinite.bool_cut
#print axioms CompleteLoopRepairInfinite.bool_le
#print axioms CompleteLoopRepairInfinite.steep_plain
#print axioms CompleteLoopRepairInfinite.often_not_rare
#print axioms CompleteLoopRepairInfinite.often_witness
#print axioms CompleteLoopRepairInfinite.flat_infinite_witness
#print axioms CompleteLoopRepairInfinite.flat_goods_NEGATIVE
