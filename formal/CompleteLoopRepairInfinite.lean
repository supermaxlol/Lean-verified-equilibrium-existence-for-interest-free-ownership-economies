import CompleteLoopRepairEquilibrium
import CompleteLoopTreeProductionInfinite

namespace CompleteLoopRepairInfinite

open Finset Filter Topology
open InstitutionalAccessControl DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairEquilibrium CompleteLoopTreeInf CompleteLoopTreeRangeInfinite
  CompleteLoopTreeProductionInfinite
open CompleteLoopTreeRange hiding run_floor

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

end CompleteLoopRepairInfinite
