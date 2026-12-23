import CompleteLoopRepairEquilibrium
import CompleteLoopTreeRangeInfiniteWitness

namespace CompleteLoopRepairInfinite

open Finset Filter Topology
open InstitutionalAccessControl DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopJoins CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CompleteLoopRepairRisk CompleteLoopRepairTree
  CompleteLoopRepairEquilibrium CompleteLoopTreeInf CompleteLoopTreeRangeInfinite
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

end CompleteLoopRepairInfinite
