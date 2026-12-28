/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreJointBallot

/-!
WIP
-/

namespace CoreNoSurvivor

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopVoteTreeCut
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever CoreJointBallot

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {sl : I → IHist S → ℝ} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {lbar M ch m0 : ℝ}

/-! ## Three people, two needed -/

/-- **Who is just content with the compute there is can be won over (PROVED).** Person `p` pays more of the levy when more of it falls on claims, and one more unit of compute is worth just its cost to `p`. Person `q` wants
more compute. The two decide together. The split is not at the bottom of the menu. Then a ballot with a little less levy on claims and a little more compute is carried. -/
theorem won_over [Nonempty S] (hA : AllocF W sl c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) {n : IHist S} {p q : I}
    (hG : VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota {p, q})
    (hlam : 0 < W.lam n) (hJ : 0 < room W c z n) (hθ : z n 3 < 1) (hτ : W.lo n < z n 2)
    (hp : lean W c z a n p < 0) (hp0 : worth W c z a n p = 0) (hq : 0 < worth W c z a n q) :
    ∃ τ ∈ Set.Icc (W.lo n) (W.hi n), ∃ θ ∈ Set.Icc (0 : ℝ) 1, MovesF W sl c z a n (yBoth W c z a n τ θ) := by
  have hy := out_pos hfull hzB hband n
  have hL : 0 < W.lam n * yN (W.full c) plain z n := mul_pos hlam hy
  set L := W.lam n * yN (W.full c) plain z n with hLd
  set R := room W c z n
  set A := L * |lean W c z a n q| + 1 with hAd
  have hA0 : 0 < A := by have := mul_nonneg hL.le (abs_nonneg (lean W c z a n q)); linarith
  set s := -(R * worth W c z a n q / (2 * A)) with hs
  have hRq := mul_pos hJ hq
  have hs0 : s < 0 := neg_neg_of_pos (by positivity)
  have hsA : -s * A = R * worth W c z a n q / 2 := by rw [hs]; field_simp
  have e : ∀ i, s * (L * dSplit (W.full c) plain z a n i) + 1 * (R * W.dInv c plain z a n i)
      = mu (W.full c) plain z a i n * (s * (L * lean W c z a n i) + R * worth W c z a n i) := fun i => by
    have hm := mu_pos' hA hfull i n
    have e1 : dSplit (W.full c) plain z a n i = mu (W.full c) plain z a i n * lean W c z a n i := rfl
    have e2 : W.dInv c plain z a n i = mu (W.full c) plain z a i n * worth W c z a n i := by
      unfold worth; rw [mul_div_cancel₀ _ hm.ne']
    rw [e1, e2]; ring
  have hev : ∀ i ∈ ({p, q} : Finset I), 0 < s * (L * dSplit (W.full c) plain z a n i) + 1 * (R * W.dInv c plain z a n i) := fun i hi => by
    rw [e]
    refine mul_pos (mu_pos' hA hfull i n) ?_
    rcases mem_insert.1 hi with rfl | hi
    · rw [hp0, mul_zero, add_zero]
      exact mul_pos_of_neg_of_neg hs0 (mul_neg_of_pos_of_neg hL hp)
    · rw [mem_singleton.1 hi]
      have h1 : s * (L * lean W c z a n q) ≥ -(-s * A) := by
        have h2 := mul_le_mul_of_nonneg_left (le_abs_self (lean W c z a n q)) hL.le
        have h3 := mul_le_mul_of_nonneg_left (show L * lean W c z a n q ≤ A by linarith) (neg_pos.2 hs0).le
        linarith
      rw [hsA] at h1
      linarith
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ ({p, q} : Finset I), GainsF W sl c z a i n (yBoth W c z a n (z n 2 + t * s) (z n 3 + t * 1)) :=
    (eventually_all_finset _).2 fun i hi => package_small hA hfull hzB hband n (fun _ => hJ) (fun _ => hθ)
      (fun h => absurd h (by norm_num)) (hev i hi)
  have near : ∀ x v : ℝ, Tendsto (fun t : ℝ => x + t * v) (𝓝[>] 0) (𝓝 x) := fun x v => by
    have : Continuous fun t : ℝ => x + t * v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨h3, h4⟩, h5, h6⟩ := ((h1.and ((near _ s).eventually_const_lt hτ)).and (((near _ 1).eventually_lt_const hθ).and self_mem_nhdsWithin)).exists
  have h6 : (0 : ℝ) < t := h6
  have h7 : z n 2 ≤ W.hi n := (hzB n).2.2.1.2
  exact ⟨_, ⟨h4.le, by linarith [mul_neg_of_pos_of_neg h6 hs0]⟩, _, ⟨by linarith [(hzB n).2.2.2.1], h5.le⟩, {p, q}, hG, h3⟩

/-- **Where the separate votes end with three such people (PROVED).** Two of them gain from more of the levy on claims and carry it to the top of the menu. One wants more compute and one less, so the third decides on it, and
the choice is where one more unit is worth just its cost to that person, or at an end. -/
theorem where_it_ends (hs : SlopesF W c z a) {n : IHist S} {p q r : I} (hA : AllocF W sl c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hpq : VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota {p, q})
    (hpr : VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota {p, r})
    (hqr : VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota {q, r})
    (hlam : 0 < W.lam n) (hJ : 0 < room W c z n) (h1 : 0 < lean W c z a n q) (h2 : 0 < lean W c z a n r)
    (h3 : 0 < worth W c z a n q) (h4 : worth W c z a n r < 0) :
    z n 2 = W.hi n ∧ (0 < worth W c z a n p → z n 3 = 1) ∧ (worth W c z a n p < 0 → z n 3 = 0) := by
  have hm := fun i => mu_pos' hA hfull i n
  have e2 : ∀ i, W.dInv c plain z a n i = mu (W.full c) plain z a i n * worth W c z a n i := fun i => by
    unfold worth; rw [mul_div_cancel₀ _ (hm i).ne']
  refine ⟨hs.split_up n _ hlam hqr fun i hi => ?_, fun h => hs.invest_up n _ hJ hpq fun i hi => ?_, fun h => hs.invest_down n _ hJ hpr fun i hi => ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · exact mul_pos (hm _) h1
    · rw [mem_singleton.1 hi]; exact mul_pos (hm _) h2
  · rw [e2]; rcases mem_insert.1 hi with rfl | hi
    · exact mul_pos (hm _) h
    · rw [mem_singleton.1 hi]; exact mul_pos (hm _) h3
  · rw [e2]; rcases mem_insert.1 hi with rfl | hi
    · exact mul_neg_of_pos_of_neg (hm _) h
    · rw [mem_singleton.1 hi]; exact mul_neg_of_pos_of_neg (hm _) h4

end CoreNoSurvivor
