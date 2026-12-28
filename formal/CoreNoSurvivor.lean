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

/-! ## The two first dates of an outcome -/

section Dates

open DatedJointExistence EndogenousLoopClosure CompleteLoopRationed CompleteLoopVoteMarket CompleteLoopLongShare
open CompleteLoopVoteNode CompleteLoopTreeRangeInfinite CompleteLoopWitness CompleteLoopVoteTreeChain

variable {W : VInf Unit I κ J} {k : ℕ} {lbar m0 M c ch : ℝ} {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ}

/-- Output from one more unit of compute, where compute is short. -/
noncomputable def adds (m : Mkt) (C K : ℝ) : ℝ := m.g * (m.bs K * C ^ (m.g - 1))

/-- The most there can be at a date that starts with capital `K`, and so the most capital at the next. -/
noncomputable def most (m : Mkt) (K : ℝ) : ℝ := m.top K + K

/-- **An outcome in a band**: a vote equilibrium of the core with no last date, whose capital and compute stay in some band above zero. -/
structure Outcome (W : VInf Unit I κ J) (lbar m0 M c ch : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ) : Prop where
  votes : W.VoteEq c z a
  m0_pos : 0 < m0
  m0_le : m0 ≤ W.P.K0
  c_pos : 0 < c
  band : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M
  cap : ∀ n, c ≤ z n 1
  full : VHypT (W.full c) lbar M ch (fun _ => m0)
  box : z ∈ ZBox (W.full c) M ch

/-- What the accounts say about the first two dates. `R` is what a claim returns at the second. -/
structure Start (W : VInf Unit I κ J) (c : ℝ) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ) : Prop where
  K_pos : 0 < z (at' 0) 0
  K_le : z (at' 0) 0 ≤ most W.prod W.P.K0
  C_pos : 0 < z (at' 0) 1
  build : z (at' 0) 1 = (1 - W.dc) * capTot W.P + spN (W.full c) plain z (at' 0) (z (at' 0) 3) / W.bc
  meal : ∀ j, eat W c z a j 0 ≤ most W.prod W.P.K0
  ret_low : ∀ j, (1 - W.P.δ) * (W.x0 j * W.P.K0) ≤ eat W c z a j 0 + a j (at' 0)
  hold_le : ∀ j, a j (at' 0) ≤ z (at' 0) 0
  hold_nonneg : ∀ j, 0 ≤ a j (at' 0)
  ret_pos : 0 < W.r c z (at' 1)
  ret : W.r c z (at' 1) * z (at' 0) 0 ≤ (W.prod.α + W.prod.γ) * W.prod.Y (z (at' 0) 1) (z (at' 0) 0) + z (at' 0) 0
  pay : ∀ j, W.ℓ j * ((W.prod.ω - W.lam (at' 1)) * W.prod.Y (z (at' 0) 1) (z (at' 0) 0)) ≤ W.y c z j (at' 1)
  eat_next : ∀ j, eat W c z a j 1 ≤ W.r c z (at' 1) * a j (at' 0) + W.y c z j (at' 1)

theorem kN_next (n : IHist Unit) : kN (W.full c) plain z (ich n ()) = z n 0 := CoreForgetsStart.kN_ich W c z n ()

theorem cap_next (n : IHist Unit) : CompleteLoopVoteTree.cap (W.full c) z (ich n ()) = z n 1 := by
  unfold CompleteLoopVoteTree.cap; rw [show (W.full c).tr.par (ich n ()) = some n from ipar_ich n ()]

theorem kN_first : kN (W.full c) plain z (at' 0) = W.P.K0 := by
  unfold kN; rw [show (W.full c).tr.par (at' 0) = none from par_zero]; rfl

theorem cap_first : CompleteLoopVoteTree.cap (W.full c) z (at' 0) = capTot W.P := by
  unfold CompleteLoopVoteTree.cap; rw [show (W.full c).tr.par (at' 0) = none from par_zero]; rfl

/-- **The accounts of the two first dates (PROVED).** -/
theorem Outcome.start [W.Plain] (h : Outcome W lbar m0 M c ch z a) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) :
    Start W c z a := by
  have hl := fun n => (links_of_vote b ho.lam_nonneg ho.lam_le h.votes h.m0_pos h.c_pos h.band h.cap h.full h.box n).1
  have hd : 0 < 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hr := fun n => CompleteLoopRiskRunsOut.ret_left b h.full h.box h.band n
  have hR := fun n => CoreOneWhenUnlike.all_ret (hl n)
  have hτ := fun n => (h.votes.split_mem n)
  have hlo : ∀ n, 0 ≤ z n 2 := fun n => by
    have h1 := (hτ n).1; rw [VInf.Plain.lo] at h1; exact b.tlo_nonneg.trans h1
  have hhi : ∀ n, z n 2 ≤ 1 := fun n => by
    have h1 := (hτ n).2; rw [VInf.Plain.hi] at h1; exact h1.trans b.thi_le_one
  have hK0 := b.reg.K0_pos
  have hC0 := capTot_pos b.reg
  have e1 : ich (at' 0) () = at' 1 := at_succ 0
  have k1 : kN (W.full c) plain z (at' 1) = z (at' 0) 0 := by rw [← e1, kN_next]
  have c1 : CompleteLoopVoteTree.cap (W.full c) z (at' 1) = z (at' 0) 1 := by rw [← e1, cap_next]
  have hKp : 0 < z (at' 0) 0 := h.m0_pos.trans_le (h.band _).1
  have hCp : 0 < z (at' 0) 1 := h.c_pos.trans_le (h.cap _)
  have y0 : yN (W.full c) plain z (at' 0) = W.prod.Y (capTot W.P) W.P.K0 := by unfold yN; rw [kN_first, cap_first]; rfl
  have y1 : yN (W.full c) plain z (at' 1) = W.prod.Y (z (at' 0) 1) (z (at' 0) 0) := by unfold yN; rw [k1, c1]; rfl
  have hY0 := b.mreg.Y_pos hC0 hK0
  have hY1 := b.mreg.Y_pos hCp hKp
  have hYt := b.mreg.Y_le_top hC0 hK0
  have goods := (hl (at' 0)).goods
  rw [kN_first, cap_first, y0] at goods
  have hcap := (hl (at' 0)).capacity
  have hcons : ∀ j, 0 < CompleteLoopVoteTreeChain.cons (W.full c) z a j (at' 0) := fun j => ((hl (at' 0)).saving j).2
  have hwork : ∀ j, CompleteLoopVoteTreeChain.cons (W.full c) z a j (at' 0) ≤ eats (W.full c) z a j (at' 0) := fun j =>
    le_add_of_nonneg_right (b.work_nonneg j _ _ (cap_first (W := W) (c := c) (z := z) ▸ hC0) (kN_first (W := W) (c := c) (z := z) ▸ hK0))
  have hsum := fun j => (single_le_sum (f := fun j => eats (W.full c) z a j (at' 0)) (fun i _ => (hcons i).le.trans (hwork i)) (mem_univ j))
  have hlam0 := mul_nonneg (ho.lam_nonneg (at' 0)) hY0.le
  have hrun : 0 ≤ W.prod.uc * min (W.prod.D W.P.K0) (capTot W.P) := mul_nonneg b.mreg.uc_pos.le (lt_min (b.mreg.D_pos hK0) hC0).le
  have hdK : (1 - W.P.δ) * W.P.K0 ≤ W.P.K0 := mul_le_of_le_one_left hK0.le (by linarith [b.δ_pos])
  have hG : ∑ j, eats (W.full c) z a j (at' 0) + z (at' 0) 0 ≤ most W.prod W.P.K0 := by
    unfold most
    have g2 : ∑ j, eats (W.full c) z a j (at' 0) + z (at' 0) 0 + iN (W.full c) plain z (at' 0) + W.lam (at' 0) * W.prod.Y (capTot W.P) W.P.K0
      + W.prod.uc * min (W.prod.D W.P.K0) (capTot W.P) = W.prod.Y (capTot W.P) W.P.K0 + (1 - W.P.δ) * W.P.K0 := goods
    linarith [hcap.1]
  have hS0 : 0 ≤ ∑ j, eats (W.full c) z a j (at' 0) := sum_nonneg fun i _ => (hcons i).le.trans (hwork i)
  have hr1 := hR (at' 1)
  rw [k1, y1] at hr1
  have hyj := fun j => VInf.Plain.y (W := W) (c := c) (z := z) j (at' 1)
  refine ⟨hKp, by linarith, hCp, ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => (h.votes.limits j _).1, hd.trans_le (hr _), ?_, fun j => ?_, fun j => ?_⟩
  · have := hcap.2.2 (at' 1) (par_succ 0)
    rw [c1, cap_first] at this; exact this
  · exact (hwork j).trans ((hsum j).trans (by linarith))
  · show _ ≤ W.r c z (at' 0) * ain (W.house c) j (a j) (at' 0) + W.y c z j (at' 0) - a j (at' 0) + a j (at' 0)
    rw [ain_zero]
    have h1 := mul_le_mul_of_nonneg_right (hr (at' 0)) (mul_nonneg (b.x0_nonneg j) hK0.le)
    have h2 : 0 ≤ W.y c z j (at' 0) := by
      rw [VInf.Plain.y]; exact mul_nonneg (b.ℓ_nonneg j) (hl (at' 0)).covers.2.le
    linarith
  · rw [h.votes.clear]
    exact single_le_sum (f := fun j => a j (at' 0)) (fun i _ => (h.votes.limits i _).1) (mem_univ j)
  · have h1 := (hl (at' 1)).capacity.1
    have h2 : rnN (W.full c) plain z (at' 1) ≤ W.prod.γ * W.prod.Y (z (at' 0) 1) (z (at' 0) 0) := by
      unfold rnN; rw [k1, c1]; exact rn_le b.mreg hCp hKp
    have h3 := mul_nonneg (mul_nonneg (hlo (at' 1)) (ho.lam_nonneg (at' 1))) hY1.le
    have h4 := mul_le_mul_of_nonneg_right (show 1 - W.P.δ ≤ 1 by linarith [b.δ_pos]) hKp.le
    rw [hr1]
    linarith
  · rw [hyj]
    refine mul_le_mul_of_nonneg_left ?_ (b.ℓ_nonneg j)
    show _ ≤ (W.prod.ω - (1 - z (at' 1) 2) * W.lam (at' 1)) * yN (W.full c) plain z (at' 1)
    rw [y1]
    have h3 := mul_nonneg (mul_nonneg (hlo (at' 1)) (ho.lam_nonneg (at' 1))) hY1.le
    linarith
  · show W.r c z (at' 1) * ain (W.house c) j (a j) (at' (0 + 1)) + W.y c z j (at' 1) - a j (at' 1) ≤ _
    rw [ain_succ]
    linarith [(h.votes.limits j (at' 1)).1]

end Dates

end CoreNoSurvivor
