/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteTreeCut

/-!
# What comes into a node

**Status: PROVED.**

Six small facts that several files read: capital, capacity and claims that come into
the first node are the start's, and at any other node what the node before carried
out. And the claims that come in add up to capital.
-/

namespace CoreReads

open Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopRationed CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut

variable {S I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)} {n m : IHist S}

theorem kN_root (h : ipar n = none) : kN (W.full c) plain z n = W.P.K0 := by
  unfold kN; rw [show (W.full c).tr.par n = none from h]; rfl

theorem kN_next (h : ipar n = some m) : kN (W.full c) plain z n = z m 0 := by
  unfold kN; rw [show (W.full c).tr.par n = some m from h]; rfl

theorem cap_root (h : ipar n = none) : cap (W.full c) z n = capTot W.P := by
  unfold cap; rw [show (W.full c).tr.par n = none from h]; rfl

theorem cap_next (h : ipar n = some m) : cap (W.full c) z n = z m 1 := by
  unfold cap; rw [show (W.full c).tr.par n = some m from h]

theorem ain_root (h : ipar n = none) (j : I) (b : IHist S → ℝ) :
    ain (W.house c) j b n = W.x0 j * W.P.K0 := by
  unfold ain; rw [show (W.house c).tr.par n = none from h]; rfl

theorem ain_next (h : ipar n = some m) (j : I) (b : IHist S → ℝ) :
    ain (W.house c) j b n = b m := by
  unfold ain; rw [show (W.house c).tr.par n = some m from h]

/-- Claims that come into a node add up to its capital. -/
theorem ain_sum {lbar : ℝ} (b : VoteBase W.toVData lbar) {a : I → IHist S → ℝ}
    (hcl : ∀ n, z n 0 = ∑ j, a j n) (n : IHist S) :
    ∑ j, ain (W.house c) j (a j) n = kN (W.full c) plain z n := by
  rcases h : ipar n with _ | m
  · rw [kN_root h]; simp only [ain_root h]
    rw [← sum_mul, b.x0_sum, one_mul]
  · rw [kN_next h, hcl m]; simp only [ain_next h]

theorem ain_nonneg {lbar : ℝ} (b : VoteBase W.toVData lbar) {j : I} {d : IHist S → ℝ}
    (hd : ∀ n, 0 ≤ d n) (n : IHist S) : 0 ≤ ain (W.house c) j d n := by
  rcases h : ipar n with _ | m
  · rw [ain_root h]; exact mul_nonneg (b.x0_nonneg j) b.reg.K0_pos.le
  · rw [ain_next h]; exact hd m

end CoreReads

#print axioms CoreReads.ain_sum
