/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreJointBallot
import CoreTwoAnswersForever

/-!
# With one ballot on two questions, no outcome may be left

In the core each ballot changes one thing at one node: how the levy is split, or how much is invested in compute. `CoreJointBallot` asks what happens when one ballot may change both. It left open whether some outcome always
survives. The answer is no. This file gives an economy of the core where separate votes have an outcome, and where one ballot on both questions is carried against every outcome.

## The idea

Three people, one vote each, two needed. The owner lives from claims. The second person works and owns nothing. The third works, owns a little, and hardly cares for the next date.

- The second and the third want the levy on claims, so that is where separate votes put it.
- The second wants more compute whenever the owner does, because others pay for it. The third never wants more.
- So the owner decides alone how much is invested. With little compute the owner wants more. With all that can be used the owner wants less. So the owner ends where one more unit is worth just what it costs.
- There the owner loses nothing from a little more compute, and the second gains. So the two trade: a little less levy on claims, a little more compute. Both gain, and they are a majority.

## PROVED

- `won_over`: the last step, for any economy of the core, with shocks, closures and small loans. It is about one node.
- `Outcome.start`: what the accounts say about the first two dates of any outcome with no last date.
- `worth_first`: what new compute is worth to each household at the first date, in goods.
- `owner_floor`: a floor on what the owner carries on. It does not know the cost of new compute, the compute at the start, or how patient the others are. This is what lets the numbers be chosen in order.
- `none_survives`: in an economy that meets `Givens`, a ballot on both questions is carried at the first date of every outcome.
- `tri_givens`: such economies exist. The order of choice is: the technology, then the compute at the start, then the cost of new compute, then how patient the third person is.
- `tri_exists`: the core's separate votes have an outcome there, with no last date.

## NEGATIVE

- `no_survivor_NEGATIVE`: the two together. The economy has yearly numbers for technology, wear, the levy and the owner. The compute at the start, the cost of new compute and the third person's patience are small numbers that exist and are not computed. It has an outcome of the separate votes, and none of its outcomes stands when one ballot may set both.

## What is known already

That a majority may find no winner when it votes on two questions at once is an old result (Plott 1967, McKelvey 1976). That voting on one question at a time can give a stable result is old too (Kramer 1972, Shepsle 1979). What is added here is that
it happens inside this economy, with its prices, its capital, its owners and workers, and no last date. It is a reason for the core's rule that each ballot has one question.

- C. R. Plott, A notion of equilibrium and its possibility under majority rule, American Economic Review, 1967.
- G. H. Kramer, Sophisticated voting over multidimensional choice spaces, Journal of Mathematical Sociology, 1972.
- R. D. McKelvey, Intransitivities in multidimensional voting models and some implications for agenda control, Journal of Economic Theory, 1976.
- K. A. Shepsle, Institutional arrangements and equilibrium in multidimensional voting models, American Journal of Political Science, 1979.

## Limits

- **Some economies, not all.** In others an outcome survives (`CoreJointBallot.alike_survive`, `CoreJointBallot.package_proof`).
- **The third person is very impatient.** The proof only says that a patience low enough exists. With rough numbers worked by hand it asks for less than one part in a million, and new compute must be cheap to build. The bounds are crude. How patient that person could be is
  not worked out.
- "Every outcome" means every vote equilibrium whose capital stays in a band above zero, and whose floor on compute is no more than the compute at the start and one that the rent can always pay for (`Outcome.full`).
- **Voters take prices, returns and capital as given**, as everywhere in the core. So the ballot that is carried need not be better for them in the end.
- It is shown at the first date only. The future is certain, and there are no loans.
- Nothing is said about what happens after such a ballot, or about an order in which proposals are made.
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
  C_low : (1 - W.dc) * capTot W.P ≤ z (at' 0) 1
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
  have hbd := hcap.2.2 (at' 1) (par_succ 0)
  rw [c1, cap_first] at hbd
  have hbd' : z (at' 0) 1 = (1 - W.dc) * capTot W.P + iN (W.full c) plain z (at' 0) / W.bc := hbd
  refine ⟨hKp, by linarith, hCp, by rw [hbd']; exact le_add_of_nonneg_right (div_nonneg hcap.1 b.bc_pos.le), ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => (h.votes.limits j _).1, hd.trans_le (hr _), ?_, fun j => ?_, fun j => ?_⟩
  · exact hbd'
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

/-- What the second date gives a household out of one more unit of compute there. -/
noncomputable def later (W : VInf Unit I κ J) (z : Plan (IHist Unit)) (a : I → IHist Unit → ℝ) (j : I) : ℝ :=
  a j (at' 0) / z (at' 0) 0 * ((W.prod.α - z (at' 1) 2 * W.lam (at' 1)) * adds W.prod (z (at' 0) 1) (z (at' 0) 0)
      + (W.prod.γ * adds W.prod (z (at' 0) 1) (z (at' 0) 0) - W.prod.uc))
    + W.ℓ j * ((W.prod.ω - (1 - z (at' 1) 2) * W.lam (at' 1)) * adds W.prod (z (at' 0) 1) (z (at' 0) 0))

theorem rank_first : (itree Unit).rank (at' 0) = 0 := rfl

theorem rank_second : (itree Unit).rank (at' 1) = 1 := rfl

/-- **What new compute is worth at the first date, in goods (PROVED).** -/
theorem worth_first [W.Plain] (h : Outcome W lbar m0 M c ch z a) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (j : I) :
    worth W c z a (at' 0) j = -W.x0 j + W.P.β j * (eat W c z a j 1 ^ (-W.σ j) / eat W c z a j 0 ^ (-W.σ j)) * (later W z a j / W.bc) := by
  have hc0 := h.votes.pos j (at' 0)
  have hm0 : mu (W.full c) plain z a j (at' 0) = eat W c z a j 0 ^ (-W.σ j) := by
    show W.P.β j ^ (itree Unit).rank (at' 0) * W.pr (at' 0) * eat W c z a j 0 ^ (-W.σ j) = _
    rw [rank_first, chance_one ho, pow_zero, one_mul, one_mul]
  have hm1 : mu (W.full c) plain z a j (at' 1) = W.P.β j * eat W c z a j 1 ^ (-W.σ j) := by
    show W.P.β j ^ (itree Unit).rank (at' 1) * W.pr (at' 1) * eat W c z a j 1 ^ (-W.σ j) = _
    rw [rank_second, chance_one ho, pow_one, mul_one]
  have hK0 := b.reg.K0_pos
  have e1 : ich (at' 0) () = at' 1 := at_succ 0
  have k1 : kN (W.full c) plain z (at' 1) = z (at' 0) 0 := by rw [← e1, kN_next]
  have c1 : CompleteLoopVoteTree.cap (W.full c) z (at' 1) = z (at' 0) 1 := by rw [← e1, cap_next]
  have x0 : xN (W.full c) plain z a (at' 0) j = W.x0 j := by
    unfold xN; rw [kN_first]
    show ain (W.house c) j (a j) (at' 0) / _ = _
    rw [ain_zero, mul_div_cancel_right₀ _ hK0.ne']
  have x1 : xN (W.full c) plain z a (at' 1) j = a j (at' 0) / z (at' 0) 0 := by
    unfold xN; rw [k1]
    show ain (W.house c) j (a j) (at' (0 + 1)) / _ = _
    rw [ain_succ]
  have e2 : mInc (W.full c) plain z a (at' 1) j = later W z a j := by
    unfold mInc mpc later adds; rw [x1, k1, c1, show (W.full c).lab j (at' 1) = W.ℓ j from congrFun (congrFun (VInf.Plain.lab (W := W)) j) _]; rfl
  have hp : 0 < eat W c z a j 0 ^ (-W.σ j) := Real.rpow_pos_of_pos hc0 _
  unfold worth VInf.dInv
  rw [Fintype.sum_unique, show ich (at' 0) (default : Unit) = at' 1 from e1, hm0, hm1, x0, e2]
  field_simp

theorem lean_first [W.Plain] (b : VoteBase W.toVData lbar) (j : I) : lean W c z a (at' 0) j = W.ℓ j - W.x0 j := by
  unfold lean xN
  rw [kN_first, show W.lab j (at' 0) = W.ℓ j from congrFun (congrFun (VInf.Plain.lab (W := W)) j) _]
  show _ - ain (W.house c) j (a j) (at' 0) / _ = _
  rw [ain_zero, mul_div_cancel_right₀ _ b.reg.K0_pos.ne']

end Dates


/-! ## No outcome survives -/

section None

open DatedJointExistence EndogenousLoopClosure CompleteLoopRationed CompleteLoopVoteMarket CompleteLoopLongShare CompleteLoopDebtOverhang
open CompleteLoopVoteNode CompleteLoopTreeRangeInfinite CompleteLoopWitness CompleteLoopVoteTreeChain CompleteLoopLongShareRisk

variable {κ J : Type*} [Fintype κ] [Fintype J] {W : VInf Unit (Fin 3) κ J} {k : ℕ} {lbar m0 M c ch aL cL : ℝ} {z : Plan (IHist Unit)} {a : Fin 3 → IHist Unit → ℝ}

theorem adds_pos {m : Mkt} (H : MktReg m) {C K : ℝ} (hC : 0 < C) (hK : 0 < K) : 0 < adds m C K :=
  mul_pos (H.γ_pos.trans_le H.γ_le_g) (mul_pos (H.bs_pos hK) (Real.rpow_pos_of_pos hC _))

/-- More compute means one more unit adds less, and more capital means it adds more. -/
theorem adds_le {m : Mkt} (H : MktReg m) {C C' K K' : ℝ} (hC : 0 < C) (hC' : C ≤ C') (hK : 0 < K) (hK' : K ≤ K') : adds m C' K ≤ adds m C K' :=
  mul_le_mul_of_nonneg_left (mul_le_mul (H.bs_mono hK hK') (Real.rpow_le_rpow_of_nonpos hC hC' (by linarith [H.g_lt_one]))
    (Real.rpow_nonneg (hC.le.trans hC') _) (H.bs_pos (hK.trans_le hK')).le) (H.γ_pos.trans_le H.γ_le_g).le

/-- With all the compute that is asked for, one more unit adds what it costs to run. -/
theorem adds_demand {m : Mkt} (H : MktReg m) (T : TopReg m) (E : ∀ {K}, 0 < K → m.γ * m.top K = m.uc * m.D K) (hg : m.g = m.γ) {K : ℝ} (hK : 0 < K) : adds m (m.D K) K = m.uc := by
  have hD := H.D_pos hK
  have h1 := E hK
  rw [top_eq H T hK] at h1
  have h2 : m.D K ^ m.g = m.D K ^ (m.g - 1) * m.D K := by
    rw [Real.rpow_sub_one hD.ne']; field_simp
  rw [h2] at h1
  unfold adds
  rw [hg] at h1 ⊢
  exact mul_right_cancel₀ hD.ne' (by linarith)

/-- **What is asked of the economy.** Person 0 owns claims and does not work. Person 1 works and owns nothing at the start. Person 2 works and owns a little, less than their part of the work. Any two of them decide.
`aL` is a floor on what the owner carries on, and `cL` a floor on what person 2 eats at the second date. Both are written in things known at the start. -/
structure Givens (W : VInf Unit (Fin 3) κ J) (lbar aL cL : ℝ) : Prop where
  two : ∀ x p q, p ≠ q → VotingPower.Decisive (W.rule.weights x) W.rule.quota {p, q}
  idle : W.ℓ 0 = 0
  owns : 0 < W.x0 0
  works : 0 < W.ℓ 1
  bare : W.x0 1 = 0
  little : 0 < W.x0 2
  less : W.x0 2 < W.ℓ 2
  levy : 0 < W.lam (at' 0)
  menu : W.tlo < W.thi
  rent_only : W.topUp = 0
  same : W.prod.g = W.prod.γ
  /-- Compute at demand is paid just what it costs to run. -/
  dem : ∀ {K}, 0 < K → W.prod.γ * W.prod.top K = W.prod.uc * W.prod.D K
  /-- The owner carries on at least `aL`. -/
  aL_pos : 0 < aL
  half : aL ≤ (1 - W.P.δ) * (W.x0 0 * W.P.K0) / 2
  floor : aL ≤ W.P.β 0 * most W.prod (most W.prod W.P.K0) ^ (1 - W.σ 0) * ((1 - W.P.δ) * (W.x0 0 * W.P.K0) / 2) ^ W.σ 0
  /-- Compute is scarce at the start. -/
  scarce : capTot W.P < W.prod.D aL
  /-- New compute costs little to build: the first rent pays for all that can be used. -/
  cheap : W.bc * W.prod.D (most W.prod W.P.K0) ≤ W.prod.rn (capTot W.P) W.P.K0
  /-- With no more compute than at the start, the owner wants more. -/
  wants : W.x0 0 * most W.prod (most W.prod W.P.K0) * W.bc < aL * ((W.prod.α - lbar + W.prod.γ) * adds W.prod (capTot W.P) aL - W.prod.uc)
  /-- Person 2 cares little for the second date. -/
  cL_pos : 0 < cL
  meal : 2 * cL ≤ W.ℓ 2 * ((W.prod.ω - lbar) * W.prod.Y ((1 - W.dc) * capTot W.P) aL)
  pay : lbar < W.prod.ω
  thrifty : W.P.β 2 * (1 - W.P.δ) ^ (1 - W.σ 2) < 1
  spends : thrift W.toVData 2 ≤ 1 / 2
  now : W.P.β 2 * (cL ^ (-W.σ 2) / most W.prod W.P.K0 ^ (-W.σ 2)) * (adds W.prod ((1 - W.dc) * capTot W.P) (most W.prod W.P.K0) / W.bc) < W.x0 2

/-- **A floor on what the owner carries on (PROVED).** It does not know the price of compute, the compute at the start, or how patient the others are. -/
theorem owner_floor [W.Plain] (G : Givens W lbar aL cL) (h : Outcome W lbar m0 M c ch z a) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (s : Start W c z a) : aL ≤ a 0 (at' 0) ∧
      eat W c z a 0 1 ^ (-W.σ 0) / eat W c z a 0 0 ^ (-W.σ 0) = 1 / (W.P.β 0 * W.r c z (at' 1)) ∧ W.r c z (at' 1) * z (at' 0) 0 ≤ most W.prod (most W.prod W.P.K0) := by
  have hβ := b.reg.β_pos 0
  have hσ := b.σ_gt_one 0
  have ha : 0 < a 0 (at' 0) := (owner_carries h.votes G.idle 0).1
  have hR := s.ret_pos
  have hc0 : 0 < eat W c z a 0 0 := h.votes.pos 0 (at' 0)
  have hc1 : 0 < eat W c z a 0 1 := h.votes.pos 0 (at' 1)
  have he := euler_line b ho hk h.votes ha
  set R := W.r c z (at' 1) with hRd
  set A := a 0 (at' 0) with hA
  set c0 := eat W c z a 0 0
  set c1 := eat W c z a 0 1
  have he : c0 ^ (-W.σ 0) = W.P.β 0 * R * c1 ^ (-W.σ 0) := he
  set B := most W.prod (most W.prod W.P.K0) with hB
  have hYt := b.mreg.Y_le_top s.C_pos s.K_pos
  have hM1 := s.K_pos.trans_le s.K_le
  have hRK : R * z (at' 0) 0 ≤ B := by
    refine s.ret.trans ?_
    have h1 := b.mreg.top_mono s.K_pos s.K_le
    have h2 : (W.prod.α + W.prod.γ) * W.prod.Y (z (at' 0) 1) (z (at' 0) 0) ≤ W.prod.Y (z (at' 0) 1) (z (at' 0) 0) :=
      mul_le_of_le_one_left (b.mreg.Y_pos s.C_pos s.K_pos).le (by linarith [b.mreg.shares, b.mreg.ω_pos])
    rw [hB]; unfold most at h1 ⊢; have h3 := s.K_le; unfold most at h3; linarith
  have hp0 := Real.rpow_pos_of_pos hc0 (-W.σ 0)
  have hp1 := Real.rpow_pos_of_pos hc1 (-W.σ 0)
  refine ⟨?_, ?_, hRK⟩
  · by_contra hlt
    push Not at hlt
    have hRA : R * A ≤ B := (mul_le_mul_of_nonneg_left (s.hold_le 0) hR.le).trans hRK
    have hB0 : 0 < B := (mul_pos hR ha).trans_le hRA
    have hq : (1 - W.P.δ) * (W.x0 0 * W.P.K0) / 2 < c0 := by linarith [s.ret_low 0, G.half]
    have hq0 : 0 < (1 - W.P.δ) * (W.x0 0 * W.P.K0) / 2 := G.aL_pos.trans_le G.half
    have hy : W.y c z 0 (at' 1) = 0 := by rw [VInf.Plain.y, G.idle, zero_mul]
    have hc1R : c1 ≤ R * A := by have := s.eat_next 0; rw [hy, add_zero] at this; exact this
    have e1 : c1 ^ W.σ 0 = W.P.β 0 * R * c0 ^ W.σ 0 := by
      rw [Real.rpow_neg hc0.le, Real.rpow_neg hc1.le] at he
      have h1 := (Real.rpow_pos_of_pos hc0 (W.σ 0)).ne'
      have h2 := (Real.rpow_pos_of_pos hc1 (W.σ 0)).ne'
      field_simp at he; linarith
    have h1 : W.P.β 0 * R * c0 ^ W.σ 0 ≤ (R * A) ^ W.σ 0 := e1 ▸ Real.rpow_le_rpow hc1.le hc1R (by linarith)
    have h2 : (R * A) ^ W.σ 0 = (R * A) * (R * A) ^ (W.σ 0 - 1) := by
      rw [Real.rpow_sub_one (mul_pos hR ha).ne']; field_simp
    have h3 : (R * A) ^ (W.σ 0 - 1) ≤ B ^ (W.σ 0 - 1) := Real.rpow_le_rpow (mul_pos hR ha).le hRA (by linarith)
    have h4 : W.P.β 0 * c0 ^ W.σ 0 ≤ A * B ^ (W.σ 0 - 1) := by
      rw [h2] at h1
      have h5 : R * (W.P.β 0 * c0 ^ W.σ 0) ≤ R * (A * B ^ (W.σ 0 - 1)) := by
        linarith [mul_le_mul_of_nonneg_left h3 (mul_pos hR ha).le]
      exact le_of_mul_le_mul_left h5 hR
    have h5 : B ^ (1 - W.σ 0) * B ^ (W.σ 0 - 1) = 1 := by rw [← Real.rpow_add hB0]; ring_nf; exact Real.rpow_zero _
    have h6 := Real.rpow_pos_of_pos hB0 (1 - W.σ 0)
    have h7 : W.P.β 0 * B ^ (1 - W.σ 0) * c0 ^ W.σ 0 ≤ A := by
      have := mul_le_mul_of_nonneg_left h4 h6.le
      calc _ = B ^ (1 - W.σ 0) * (W.P.β 0 * c0 ^ W.σ 0) := by ring
        _ ≤ _ := this
        _ = A * (B ^ (1 - W.σ 0) * B ^ (W.σ 0 - 1)) := by ring
        _ = A := by rw [h5, mul_one]
    have h8 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq0.le hq.le (by linarith : 0 ≤ W.σ 0)) (mul_pos hβ h6).le
    linarith [G.floor]
  · rw [he]; field_simp

/-- **No outcome in a band above zero survives a ballot on two questions (PROVED).** In every outcome of the core with no last date, whose compute floor is at most the compute at the start, some ballot that sets the split and the
investment of the first date together is carried. -/
theorem none_survives [W.Plain] (G : Givens W lbar aL cL) (h : Outcome W lbar m0 M c ch z a) (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    (hcT : c ≤ capTot W.P) :
    ∃ τ ∈ Set.Icc (W.lo (at' 0)) (W.hi (at' 0)), ∃ θ ∈ Set.Icc (0 : ℝ) 1, MovesF W (fun _ _ => 0) c z a (at' 0) (yBoth W c z a (at' 0) τ θ) := by
  have s := h.start b ho
  obtain ⟨hA, hμ, hRK⟩ := owner_floor G h b ho hk s
  have hv : VoteEqF W (fun _ _ => 0) c z a := (zero_is_core_inf b.reg.K0_pos b.x0_nonneg fun n =>
    (links_of_vote b ho.lam_nonneg ho.lam_le h.votes h.m0_pos h.c_pos h.band h.cap h.full h.box n).1.owned.1).2 h.votes
  have hs := slopes_of_votes hv h.full h.box h.band
  have hdec : ∀ p q, p ≠ q → VotingPower.Decisive ((W.rl (at' 0)).weights (vw (W.full c) plain z a (at' 0))) (W.rl (at' 0)).quota {p, q} := fun p q hpq => by
    rw [show W.rl (at' 0) = W.rule from congrFun (VInf.Plain.rl (W := W)) _]; exact G.two _ p q hpq
  -- numbers
  have hK0 := b.reg.K0_pos
  have hC0 := capTot_pos b.reg
  have hbc := b.bc_pos
  have hdc : 0 < 1 - W.dc := by linarith [b.dc_lt_one]
  have hlow : 0 < (1 - W.dc) * capTot W.P := mul_pos hdc hC0
  have hKp := s.K_pos
  have hKa : aL ≤ z (at' 0) 0 := hA.trans (s.hold_le 0)
  have hM1 := hKp.trans_le s.K_le
  have hDa := b.mreg.D_mono G.aL_pos hKa
  have hDM := b.mreg.D_mono hKp s.K_le
  have hR := s.ret_pos
  have hap : 0 < a 0 (at' 0) := G.aL_pos.trans_le hA
  have hβ := b.reg.β_pos 0
  have hlam := ho.lam_nonneg (at' 1)
  have hlamle := ho.lam_le (at' 1)
  have hτ1 := h.votes.split_mem (at' 1)
  rw [VInf.Plain.lo, VInf.Plain.hi] at hτ1
  have ht0 : 0 ≤ z (at' 1) 2 := b.tlo_nonneg.trans hτ1.1
  have ht1 : z (at' 1) 2 ≤ 1 := hτ1.2.trans b.thi_le_one
  have hx1 : z (at' 1) 2 * W.lam (at' 1) ≤ lbar := (mul_le_of_le_one_left hlam ht1).trans hlamle
  have hx2 : (1 - z (at' 1) 2) * W.lam (at' 1) ≤ lbar := (mul_le_of_le_one_left hlam (by linarith)).trans hlamle
  have hx0 : 0 ≤ z (at' 1) 2 * W.lam (at' 1) := mul_nonneg ht0 hlam
  have hx3 : 0 ≤ (1 - z (at' 1) 2) * W.lam (at' 1) := mul_nonneg (by linarith) hlam
  set C := z (at' 0) 1 with hCd
  set K := z (at' 0) 0 with hKd
  have hAd : 0 < adds W.prod C K := adds_pos b.mreg s.C_pos hKp
  set e := adds W.prod C K with hed
  set g := (W.prod.α - z (at' 1) 2 * W.lam (at' 1)) * e + (W.prod.γ * e - W.prod.uc) with hgd
  have hyard : 0 < W.prod.ω - (1 - z (at' 1) 2) * W.lam (at' 1) := by linarith [G.pay]
  have hlat : ∀ j, later W z a j = a j (at' 0) / K * g + W.ℓ j * ((W.prod.ω - (1 - z (at' 1) 2) * W.lam (at' 1)) * e) := fun j => rfl
  -- the owner's slope
  have hw0 : worth W c z a (at' 0) 0 = -W.x0 0 + a 0 (at' 0) * g / (W.r c z (at' 1) * K * W.bc) := by
    rw [worth_first h b ho, hμ, hlat, G.idle]
    field_simp; ring
  have hden : 0 < W.r c z (at' 1) * K * W.bc := mul_pos (mul_pos hR hKp) hbc
  have hgpos : 0 ≤ worth W c z a (at' 0) 0 → 0 < g := fun hw => by
    rw [hw0] at hw
    have h1 : 0 < a 0 (at' 0) * g / (W.r c z (at' 1) * K * W.bc) := by linarith [G.owns]
    exact (mul_pos_iff_of_pos_left hap).1 ((div_pos_iff_of_pos_right hden).1 h1)
  -- the worker without claims
  have hw1 : 0 < g → 0 < worth W c z a (at' 0) 1 := fun hg => by
    rw [worth_first h b ho, G.bare, hlat]
    have h1 : 0 < W.P.β 1 * (eat W c z a 1 1 ^ (-W.σ 1) / eat W c z a 1 0 ^ (-W.σ 1)) :=
      mul_pos (b.reg.β_pos 1) (div_pos (Real.rpow_pos_of_pos (h.votes.pos 1 (at' 1)) _) (Real.rpow_pos_of_pos (h.votes.pos 1 (at' 0)) _))
    have h2 := mul_nonneg (div_nonneg (s.hold_nonneg 1) hKp.le) hg.le
    have h3 := mul_pos G.works (mul_pos hyard hAd)
    rw [neg_zero, zero_add]
    exact mul_pos h1 (div_pos (by linarith) hbc)
  -- the impatient worker
  have hw2 : worth W c z a (at' 0) 2 < 0 := by
    rw [worth_first h b ho]
    have h1 : later W z a 2 ≤ adds W.prod ((1 - W.dc) * capTot W.P) (most W.prod W.P.K0) := by
      refine le_trans ?_ (adds_le b.mreg hlow s.C_low hKp s.K_le)
      rw [hlat]
      have h2 : a 2 (at' 0) / K ≤ 1 := (div_le_one hKp).2 (s.hold_le 2)
      have h3 : 0 ≤ a 2 (at' 0) / K := div_nonneg (s.hold_nonneg 2) hKp.le
      have h4 : g ≤ (W.prod.α + W.prod.γ) * e := by rw [hgd]; linarith [mul_nonneg hx0 hAd.le, b.mreg.uc_pos]
      have h5 : W.ℓ 2 ≤ 1 := by rw [← b.ℓ_sum]; exact single_le_sum (fun i _ => b.ℓ_nonneg i) (mem_univ _)
      have h6 : 0 ≤ (W.prod.α + W.prod.γ) * e := mul_nonneg (by linarith [b.mreg.α_pos, b.mreg.γ_pos]) hAd.le
      have h7 := (mul_le_mul_of_nonneg_left h4 h3).trans (mul_le_of_le_one_left h6 h2)
      have h8 := mul_le_of_le_one_left (mul_pos hyard hAd).le h5
      have h9 := mul_nonneg hx3 hAd.le
      have h10 := mul_le_mul_of_nonneg_right b.mreg.shares hAd.le
      linarith
    have h2 : cL ≤ eat W c z a 2 1 := by
      have h3 := CompleteLoopLongShareRisk.spends b ho G.thrifty (bestAt_of_vote h.votes 2) (at' 1)
        (fun m _ => CompleteLoopRiskRunsOut.ret_left b h.full h.box h.band m)
        (fun m _ => by
          rw [VInf.Plain.y]
          exact mul_nonneg (b.ℓ_nonneg 2) (links_of_vote b ho.lam_nonneg ho.lam_le h.votes h.m0_pos h.c_pos h.band h.cap h.full h.box m).1.covers.2.le)
      have h4 := s.pay 2
      have h5 := b.mreg.Y_mono hlow s.C_low G.aL_pos hKa
      have h6 : 0 < W.prod.ω - lbar := by linarith [G.pay]
      have h7 : 0 < W.ℓ 2 := G.little.trans G.less
      have h8 := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : W.prod.ω - lbar ≤ W.prod.ω - W.lam (at' 1)) h5 (b.mreg.Y_pos hlow G.aL_pos).le (by linarith)) h7.le
      have h9 : 0 ≤ W.r c z (at' 1) * ain (W.house c) 2 (a 2) (at' 1) := mul_nonneg hR.le (by
        show 0 ≤ ain (W.house c) 2 (a 2) (at' (0 + 1)); rw [ain_succ]; exact s.hold_nonneg 2)
      have h10 := G.meal
      have h11 : 2 * cL ≤ W.r c z (at' 1) * ain (W.house c) 2 (a 2) (at' 1) + W.y c z 2 (at' 1) := by linarith
      have h12 := mul_le_mul_of_nonneg_right (by linarith [G.spends] : (1 : ℝ) / 2 ≤ 1 - thrift W.toVData 2) (by linarith [G.cL_pos] : 0 ≤ W.r c z (at' 1) * ain (W.house c) 2 (a 2) (at' 1) + W.y c z 2 (at' 1))
      have h13 : (1 - thrift W.toVData 2) * (W.r c z (at' 1) * ain (W.house c) 2 (a 2) (at' 1) + W.y c z 2 (at' 1)) ≤ eat W c z a 2 1 := h3
      linarith
    have hσ := b.σ_gt_one 2
    have hc0 : 0 < eat W c z a 2 0 := h.votes.pos 2 (at' 0)
    have hc1 : 0 < eat W c z a 2 1 := h.votes.pos 2 (at' 1)
    have h3 : eat W c z a 2 1 ^ (-W.σ 2) ≤ cL ^ (-W.σ 2) := Real.rpow_le_rpow_of_nonpos G.cL_pos h2 (by linarith)
    have h4 : most W.prod W.P.K0 ^ (-W.σ 2) ≤ eat W c z a 2 0 ^ (-W.σ 2) := Real.rpow_le_rpow_of_nonpos hc0 (s.meal 2) (by linarith)
    have h5 := Real.rpow_pos_of_pos hM1 (-W.σ 2)
    have h6 : eat W c z a 2 1 ^ (-W.σ 2) / eat W c z a 2 0 ^ (-W.σ 2) ≤ cL ^ (-W.σ 2) / most W.prod W.P.K0 ^ (-W.σ 2) :=
      div_le_div₀ (Real.rpow_nonneg G.cL_pos.le _) h3 h5 h4
    have h7 : 0 < eat W c z a 2 1 ^ (-W.σ 2) / eat W c z a 2 0 ^ (-W.σ 2) := div_pos (Real.rpow_pos_of_pos hc1 _) (Real.rpow_pos_of_pos hc0 _)
    have h8 := adds_pos b.mreg hlow hM1
    have h9 := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hbc.le) (mul_pos (b.reg.β_pos 2) h7).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6 (b.reg.β_pos 2).le) (div_pos h8 hbc).le)
    linarith [G.now]
  -- what the share does
  have hDl : (1 - W.dc) * capTot W.P ≤ capTot W.P := mul_le_of_le_one_left hC0.le (by linarith [b.dc_nonneg])
  have hgap : capTot W.P < W.prod.D K := G.scarce.trans_le hDa
  have htopN : topN (W.full c) plain z (at' 0) = W.bc * (W.prod.D K - (1 - W.dc) * capTot W.P) := by
    unfold topN
    rw [topUpN_zero _ _ _ G.rent_only, add_zero, cap_first]
    show min (rnN (W.full c) plain z (at' 0)) (W.bc * max 0 (W.prod.D K - (1 - W.dc) * capTot W.P)) = _
    rw [max_eq_right (by linarith)]
    refine min_eq_right ?_
    unfold rnN; rw [kN_first, cap_first]
    refine le_trans ?_ G.cheap
    exact mul_le_mul_of_nonneg_left (by linarith) hbc.le
  have hbaseN : baseN (W.full c) z (at' 0) = W.bc * max 0 (c - (1 - W.dc) * capTot W.P) := by
    unfold baseN; rw [cap_first]; rfl
  have hroom : 0 < room W c z (at' 0) := by
    unfold room; rw [htopN, hbaseN, ← mul_sub]
    refine mul_pos hbc (sub_pos.2 (max_lt (by linarith) (by linarith)))
  have hbuild : C = (1 - W.dc) * capTot W.P + (baseN (W.full c) z (at' 0) + z (at' 0) 3 * room W c z (at' 0)) / W.bc := by
    rw [← sp_eq]; exact s.build
  have hone : z (at' 0) 3 = 1 → worth W c z a (at' 0) 0 < 0 := fun h1 => by
    have hC : C = W.prod.D K := by
      rw [hbuild, h1, one_mul]; unfold room; rw [add_sub_cancel, htopN, mul_div_cancel_left₀ _ hbc.ne']; ring
    have he : e = W.prod.uc := by rw [hed, hC]; exact adds_demand b.mreg b.top G.dem G.same hKp
    have hg : g < 0 := by
      rw [hgd, he]
      have h2 : W.prod.α + W.prod.γ - 1 < 0 := by linarith [b.mreg.shares, b.mreg.ω_pos]
      have h3 := mul_neg_of_neg_of_pos h2 b.mreg.uc_pos
      linarith [mul_nonneg hx0 b.mreg.uc_pos.le]
    rw [hw0]
    linarith [div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hap hg) hden, G.owns]
  have hzero : z (at' 0) 3 = 0 → 0 < worth W c z a (at' 0) 0 := fun h1 => by
    have hC : C ≤ capTot W.P := by
      rw [hbuild, h1, zero_mul, add_zero, hbaseN, mul_div_cancel_left₀ _ hbc.ne']
      have : max 0 (c - (1 - W.dc) * capTot W.P) ≤ capTot W.P - (1 - W.dc) * capTot W.P := max_le (by linarith) (by linarith)
      linarith
    have h2 : adds W.prod (capTot W.P) aL ≤ e := adds_le b.mreg s.C_pos hC G.aL_pos hKa
    have hB := b.mreg.top_mono hK0 le_rfl
    have hB0 : 0 < most W.prod (most W.prod W.P.K0) := (mul_pos hR hKp).trans_le hRK
    have h3 := G.wants
    have h4 : 0 < (W.prod.α - lbar + W.prod.γ) * adds W.prod (capTot W.P) aL - W.prod.uc :=
      (mul_pos_iff_of_pos_left G.aL_pos).1 ((mul_pos (mul_pos G.owns hB0) hbc).trans h3)
    have h5 : (W.prod.α - lbar + W.prod.γ) * adds W.prod (capTot W.P) aL - W.prod.uc ≤ g := by
      have h6 : 0 < adds W.prod (capTot W.P) aL := adds_pos b.mreg hC0 G.aL_pos
      have h7 : 0 < W.prod.α - lbar + W.prod.γ := (pos_iff_pos_of_mul_pos (by linarith [b.mreg.uc_pos] : 0 < (W.prod.α - lbar + W.prod.γ) * adds W.prod (capTot W.P) aL)).2 h6
      have h8 := mul_le_mul_of_nonneg_left h2 h7.le
      have h9 := mul_le_mul_of_nonneg_right hx1 hAd.le
      rw [hgd]; linarith
    have h6 := mul_le_mul hA h5 h4.le hap.le
    have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRK hbc.le) G.owns.le
    rw [hw0]
    have h8 : W.x0 0 < a 0 (at' 0) * g / (W.r c z (at' 1) * K * W.bc) := by rw [lt_div_iff₀ hden]; linarith
    linarith
  -- the split
  have hm : ∀ j, 0 < mu (W.full c) plain z a j (at' 0) := fun j => mu_pos' hv.toAllocF h.full j _
  have hsp : ∀ i, dSplit (W.full c) plain z a (at' 0) i = mu (W.full c) plain z a i (at' 0) * (W.ℓ i - W.x0 i) := fun i => by
    rw [← lean_first (c := c) (z := z) (a := a) b i]; rfl
  have hin : ∀ i, W.dInv c plain z a (at' 0) i = mu (W.full c) plain z a i (at' 0) * worth W c z a (at' 0) i := fun i => by
    unfold worth; rw [mul_div_cancel₀ _ (hm i).ne']
  have htop : z (at' 0) 2 = W.hi (at' 0) := hs.split_up _ {1, 2} G.levy (hdec 1 2 (by decide)) fun i hi => by
    rw [hsp]; refine mul_pos (hm i) ?_
    rcases mem_insert.1 hi with rfl | hi
    · rw [G.bare]; linarith [G.works]
    · rw [mem_singleton.1 hi]; linarith [G.less]
  rcases lt_trichotomy (worth W c z a (at' 0) 0) 0 with hw | hw | hw
  · refine absurd (hzero (hs.invest_down _ {0, 2} hroom (hdec 0 2 (by decide)) fun i hi => ?_)) (not_lt.2 hw.le)
    rw [hin]; refine mul_neg_of_pos_of_neg (hm i) ?_
    rcases mem_insert.1 hi with rfl | hi
    · exact hw
    · rw [mem_singleton.1 hi]; exact hw2
  · have h1 := hw1 (hgpos hw.ge)
    have h2 : z (at' 0) 3 < 1 := (h.votes.share_mem _).2.lt_of_ne fun e => (hone e).ne hw
    refine won_over (p := 0) (q := 1) hv.toAllocF h.full h.box h.band (hdec 0 1 (by decide)) G.levy hroom h2 ?_ ?_ hw h1
    · rw [htop, VInf.Plain.lo, VInf.Plain.hi]; exact G.menu
    · rw [lean_first b, G.idle]; linarith [G.owns]
  · refine absurd (hone (hs.invest_up _ {0, 1} hroom (hdec 0 1 (by decide)) fun i hi => ?_)) (not_lt.2 hw.le)
    rw [hin]; refine mul_pos (hm i) ?_
    rcases mem_insert.1 hi with rfl | hi
    · exact hw
    · rw [mem_singleton.1 hi]; exact hw1 (hgpos hw.le)

end None

/-! ## Yearly numbers -/

section Numbers

open DatedJointExistence EndogenousLoopClosure CompleteLoopRationed CompleteLoopVoteMarket CompleteLoopLongShare CompleteLoopDebtOverhang CoreTwoAnswersForever

/-- The core's yearly technology for three people: shares `0.33` for capital and `0.05` for compute, capital loses 8% a year and starts at 64. The first compute is `C`. The owner's patience is `0.94`, person 1's `0.9`, and
person 2's `β`. -/
noncomputable def triP (C β : ℝ) : CanonicalPrimitives (Fin 3) (Fin 1) (Fin 1) where
  β := ![47 / 50, 9 / 10, β]
  A := 16
  α := 33 / 100
  γ := 1 / 20
  δ := 2 / 25
  lam := 0
  Lbar := 1
  K0 := 64
  x0 := fun _ => 1 / 3
  q := fun _ => 4 / 5
  a := fun _ => 1
  cap := fun _ => C
  retainedRate := 0
  floorRate := 0

/-- The economy. Person 0 has nine tenths of the claims and does not work. Person 1 does half of the work and has no claims. Person 2 does the other half and has a tenth of the claims. One vote each, and two
carry a change. Compute loses a fifth a year, and a unit of it costs `b`. The split may be anything. -/
noncomputable def triD (C b β : ℝ) : VData (Fin 3) (Fin 1) (Fin 1) where
  P := triP C β
  x0 := ![9 / 10, 0, 1 / 10]
  σ := ![3 / 2, 2, 2]
  ℓ := ![0, 1 / 2, 1 / 2]
  prod := fixedL (triP C β)
  work := fun _ _ _ => 0
  dc := 1 / 5
  bc := b
  tlo := 0
  thi := 1
  rule := CoreTwoAnswers.oneVote

/-- A certain future with a levy of 2% of output and financing open. -/
noncomputable def triW (C b β : ℝ) : VInf Unit (Fin 3) (Fin 1) (Fin 1) :=
  { triD C b β with lam := fun _ => 1 / 50, kap := fun _ => 1, pr := fun _ => 1 }

instance (C b β : ℝ) : (triW C b β).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {C b β : ℝ}

theorem triP_regular (hC : 0 < C) (hβ : 0 < β) : Regular (triP C β) where
  β_pos := fun i => by fin_cases i <;> simp [triP, hβ]
  A_pos := by norm_num [triP]
  α_pos := by norm_num [triP]
  α_lt_one := by norm_num [triP]
  δ_le_one := by norm_num [triP]
  K0_pos := by norm_num [triP]
  x0_pos := fun _ => by norm_num [triP]
  x0_sum := by simp [triP]
  Lbar_pos := by norm_num [triP]
  γ_pos := by norm_num [triP]
  γ_lt_one := by norm_num [triP]
  unitCost_pos := by simp [triP, JointComputeFactorChoice.unitCost]
  cap_nonneg := fun _ => hC.le
  cap_pos := by simpa [triP] using hC

theorem triP_lt : (triP C β).α + (triP C β).γ < 1 := by norm_num [triP]

theorem tri_cap : capTot (triP C β) = C := by simp [capTot, triP]

theorem tri_base (hC : 0 < C) (hb : 0 < b) (hβ : 0 < β) (hβ1 : β < 1) : VoteBase (triD C b β) (1 / 50) where
  reg := triP_regular hC hβ
  mreg := fixedL_reg (triP_regular hC hβ) triP_lt
  top := fixedL_top (triP_regular hC hβ) triP_lt
  β_lt_one := fun i => by fin_cases i <;> simp [triD, triP, hβ1] <;> norm_num
  σ_gt_one := fun i => by fin_cases i <;> norm_num [triD]
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [triD]
  ℓ_sum := by simp [triD, Fin.sum_univ_three]; norm_num
  δ_pos := by norm_num [triD, triP]
  δ_lt_one := by norm_num [triD, triP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [triD]
  thi_le_one := le_rfl
  cap_ok := by show (1 : ℝ) * (1 / 50) < 33 / 100; norm_num
  wage_ok := by show ((1 : ℝ) - 0) * (1 / 50) < 1 - 33 / 100 - 1 / 20; norm_num
  x0_nonneg := fun j => by fin_cases j <;> norm_num [triD]
  x0_sum := by simp [triD, Fin.sum_univ_three]; norm_num
  able := fun j => by fin_cases j <;> norm_num [triD]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C' K _ _ => by
    show ∑ _j : Fin 3, (0 : ℝ) = (1 - 33 / 100 - 1 / 20 - (1 - 33 / 100 - 1 / 20)) * _
    simp
  dc_nonneg := by norm_num [triD]
  dc_lt_one := by norm_num [triD]
  bc_pos := hb
  quota := le_rfl
  weights_cont := fun _ => continuous_const

theorem tri_ok : InfOK (triW C b β) (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 50; norm_num
  lam_le := fun _ => le_rfl
  open_or := fun _ => Or.inr rfl
  rows := fun n => by show row _ (fun _ => 1) n ≤ 0; rw [row_eq]; simp
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by show ∑ _s : Unit, (1 : ℝ) = 1; simp

theorem tri_means (j : Fin 3) : 0 < (triW C b β).ℓ j ∨ (triW C b β).P.β j * (1 - (triW C b β).P.δ) ^ (1 - (triW C b β).σ j) < 1 := by
  fin_cases j
  · right
    have h := (four_means 1).resolve_left (by norm_num [fourD])
    norm_num [fourD, fourP, CompleteLoopTreeRangeWitness.scarceP, CompleteLoopCapitalRange.ordP] at h
    norm_num [triW, triD, triP]
    exact h
  · left; norm_num [triW, triD]
  · left; norm_num [triW, triD]

/-- **There are outcomes (PROVED).** -/
theorem tri_exists (hC : 0 < C) (hb : 0 < b) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ m0 M c ch z a, c ≤ C ∧ Outcome (triW C b β) (1 / 50) m0 M c ch z a := by
  have B := tri_base hC hb hβ hβ1
  obtain ⟨m0, M, c, cT, ch, hB, hcT⟩ := bands_low B 0
  obtain ⟨z, a, r⟩ := run_exists (W := triW C b β) B tri_ok tri_means hB hcT
  exact ⟨m0, M, cT, ch, z, a, tri_cap (C := C) (β := β) ▸ hcT, r.votes, r.m0_pos, hB.2.1, r.cT_pos, r.band, r.cap, r.full, r.box⟩

/-- The technology is the same whatever compute there is and however patient person 2 is. -/
noncomputable def triM : Mkt := fixedL (triP 1 (1 / 2))

theorem tri_prod : (triD C b β).prod = triM := rfl

theorem triM_reg : MktReg triM := fixedL_reg (triP_regular one_pos (by norm_num)) triP_lt

theorem triM_dem {K : ℝ} (hK : 0 < K) : triM.γ * triM.top K = triM.uc * triM.D K :=
  CompleteLoopComputeRent.share_demand (triP_regular one_pos (by norm_num)) hK

/-- One more unit adds without limit when there is little compute. -/
theorem adds_big {K : ℝ} (hK : 0 < K) (x : ℝ) : ∀ᶠ C in 𝓝[>] (0 : ℝ), x < adds triM C K := by
  have h1 : Tendsto (fun C : ℝ => C ^ (triM.g - 1)) (𝓝[>] 0) atTop := tendsto_rpow_neg_nhdsGT_zero (by linarith [triM_reg.g_lt_one])
  have h2 := h1.const_mul_atTop (mul_pos (triM_reg.γ_pos.trans_le triM_reg.γ_le_g) (triM_reg.bs_pos hK))
  filter_upwards [h2.eventually_gt_atTop x] with C h
  unfold adds; rwa [← mul_assoc]

/-- **The order of choice (PROVED).** First the technology, then little compute at the start, then a low cost of new compute, then how little person 2 cares for the next date. -/
theorem tri_givens : ∃ C b β aL cL : ℝ, 0 < C ∧ 0 < b ∧ 0 < β ∧ β < 1 ∧ Givens (triW C b β) (1 / 50) aL cL := by
  have H := triM_reg
  have h64 : (0 : ℝ) < 64 := by norm_num
  have top_pos : ∀ {K}, 0 < K → 0 < triM.top K := fun hK => (H.Y_pos one_pos hK).trans_le (H.Y_le_top one_pos hK)
  have most_pos : ∀ {K}, 0 < K → 0 < most triM K := fun hK => add_pos (top_pos hK) hK
  set M1 := most triM 64 with hM1
  have hM1p : 0 < M1 := most_pos h64
  set B := most triM M1 with hB
  have hBp : 0 < B := most_pos hM1p
  set q : ℝ := (1 - 2 / 25) * (9 / 10 * 64) / 2 with hq
  have hq0 : 0 < q := by rw [hq]; norm_num
  have hf : 0 < 47 / 50 * B ^ (1 - 3 / 2 : ℝ) * q ^ (3 / 2 : ℝ) := by positivity
  set aL := min q (47 / 50 * B ^ (1 - 3 / 2 : ℝ) * q ^ (3 / 2 : ℝ)) with haL
  have haL0 : 0 < aL := lt_min hq0 hf
  have haq : aL ≤ 64 := (min_le_left _ _).trans (by rw [hq]; norm_num)
  have hu := H.uc_pos
  obtain ⟨C, ⟨hC1, hC2⟩, hC0⟩ := (((adds_big haL0 (triM.uc / (33 / 100 - 1 / 50 + 1 / 20))).and
    ((eventually_lt_nhds (H.D_pos haL0)).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have hC0 : 0 < C := hC0
  have hwant : 0 < (33 / 100 - 1 / 50 + 1 / 20) * adds triM C aL - triM.uc := by
    rw [div_lt_iff₀ (by norm_num)] at hC1; linarith
  have hrn : 0 < triM.rn C 64 := (H.rn_pos_iff hC0 h64).2 (hC2.trans_le (H.D_mono haL0 haq))
  have hDM := H.D_pos hM1p
  set b := min (triM.rn C 64 / triM.D M1) (aL * ((33 / 100 - 1 / 50 + 1 / 20) * adds triM C aL - triM.uc) / (2 * (9 / 10 * B))) with hbd
  have hb0 : 0 < b := lt_min (div_pos hrn hDM) (div_pos (mul_pos haL0 hwant) (by positivity))
  have hdC : 0 < (1 - 1 / 5) * C := by positivity
  set cL := 1 / 2 * ((62 / 100 - 1 / 50) * triM.Y ((1 - 1 / 5) * C) aL) / 2 with hcL
  have hcL0 : 0 < cL := by have := H.Y_pos hdC haL0; positivity
  set X := cL ^ (-2 : ℝ) / M1 ^ (-2 : ℝ) * (adds triM ((1 - 1 / 5) * C) M1 / b) with hX
  have hX0 : 0 < X := by have := adds_pos H hdC hM1p; positivity
  set β := min (1 / 8) (1 / (20 * X)) with hβd
  have hβ0 : 0 < β := lt_min (by norm_num) (by positivity)
  have hβ8 : β ≤ 1 / 8 := min_le_left _ _
  have hinv : (1 - 2 / 25 : ℝ) ^ (1 - 2 : ℝ) = 25 / 23 := by
    rw [show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  have hcap : capTot (triP C β) = C := tri_cap
  refine ⟨C, b, β, aL, cL, hC0, hb0, hβ0, by linarith, ?_⟩
  exact
    { two := fun x p q hpq => by
        show 1 / 2 * ∑ _i : Fin 3, (1 : ℝ) < ∑ _i ∈ ({p, q} : Finset (Fin 3)), (1 : ℝ)
        rw [sum_pair hpq]; norm_num
      idle := rfl
      owns := by show (0 : ℝ) < 9 / 10; norm_num
      works := by show (0 : ℝ) < 1 / 2; norm_num
      bare := rfl
      little := by show (0 : ℝ) < 1 / 10; norm_num
      less := by show (1 / 10 : ℝ) < 1 / 2; norm_num
      levy := by show (0 : ℝ) < 1 / 50; norm_num
      menu := by show (0 : ℝ) < 1; norm_num
      rent_only := rfl
      same := rfl
      dem := fun hK => triM_dem hK
      aL_pos := haL0
      half := min_le_left _ _
      floor := min_le_right _ _
      scarce := by show capTot (triP C β) < _; rw [hcap]; exact hC2
      cheap := by
        show b * triM.D M1 ≤ triM.rn (capTot (triP C β)) 64
        rw [hcap]; exact (le_div_iff₀ hDM).1 (min_le_left _ _)
      wants := by
        show 9 / 10 * B * b < aL * ((33 / 100 - 1 / 50 + 1 / 20) * adds triM (capTot (triP C β)) aL - triM.uc)
        rw [hcap]
        have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (9 / 10 * B))).1 (min_le_right (triM.rn C 64 / triM.D M1) (aL * ((33 / 100 - 1 / 50 + 1 / 20) * adds triM C aL - triM.uc) / (2 * (9 / 10 * B))))
        rw [← hbd] at h1
        have h2 : 0 < 9 / 10 * B * b := by positivity
        linarith
      cL_pos := hcL0
      meal := by
        show 2 * cL ≤ 1 / 2 * ((1 - 33 / 100 - 1 / 20 - 1 / 50) * triM.Y ((1 - 1 / 5) * capTot (triP C β)) aL)
        rw [hcap, hcL]; exact le_of_eq (by ring)
      pay := by show (1 / 50 : ℝ) < 1 - 33 / 100 - 1 / 20; norm_num
      thrifty := by
        show β * (1 - 2 / 25 : ℝ) ^ (1 - 2 : ℝ) < 1
        rw [hinv]; linarith
      spends := by
        show (β * (1 - 2 / 25 : ℝ) ^ (1 - 2 : ℝ)) ^ (1 / 2 : ℝ) ≤ 1 / 2
        rw [hinv, ← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
      now := by
        show β * (cL ^ (-2 : ℝ) / M1 ^ (-2 : ℝ)) * (adds triM ((1 - 1 / 5) * capTot (triP C β)) M1 / b) < 1 / 10
        rw [hcap, mul_assoc, ← hX]
        have h1 := (le_div_iff₀ (by positivity : 0 < 20 * X)).1 (min_le_right (1 / 8) (1 / (20 * X)))
        rw [← hβd] at h1
        linarith }

/-- **NEGATIVE: with ballots on two questions the core can be left with no outcome.** An economy of three people with yearly numbers and no last date. It has outcomes in which nothing changes when the split and the investment are voted on
one at a time. In every such outcome in a band above zero, a ballot that sets both at the first date is carried. -/
theorem no_survivor_NEGATIVE : ∃ C b β : ℝ, 0 < C ∧ 0 < b ∧ 0 < β ∧ β < 1 ∧ (∃ m0 M c ch z a, c ≤ C ∧ Outcome (triW C b β) (1 / 50) m0 M c ch z a) ∧
    ∀ m0 M c ch z a, c ≤ C → Outcome (triW C b β) (1 / 50) m0 M c ch z a →
      ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ θ ∈ Set.Icc (0 : ℝ) 1, (triW C b β).Moves c z a (at' 0) (yBoth (triW C b β) c z a (at' 0) τ θ) := by
  obtain ⟨C, b, β, aL, cL, hC, hb, hβ, hβ1, G⟩ := tri_givens
  refine ⟨C, b, β, hC, hb, hβ, hβ1, tri_exists hC hb hβ hβ1, fun m0 M c ch z a hc h => ?_⟩
  have B := tri_base hC hb hβ hβ1
  obtain ⟨τ, h1, θ, h2, h3⟩ := none_survives G h B tri_ok (fun _ => rfl) (by show c ≤ capTot (triP C β); rw [tri_cap]; exact hc)
  refine ⟨τ, h1, θ, h2, (moves_core (fun n => ?_) B.reg.K0_pos B.x0_nonneg (fun j n => (h.votes.limits j n).1) _ _).1 h3⟩
  exact (CompleteLoopWitness.links_of_vote B tri_ok.lam_nonneg tri_ok.lam_le h.votes h.m0_pos h.c_pos h.band h.cap h.full h.box n).1.owned.1

end Numbers

end CoreNoSurvivor

#print axioms CoreNoSurvivor.won_over
#print axioms CoreNoSurvivor.adds
#print axioms CoreNoSurvivor.most
#print axioms CoreNoSurvivor.Outcome
#print axioms CoreNoSurvivor.Start
#print axioms CoreNoSurvivor.kN_next
#print axioms CoreNoSurvivor.cap_next
#print axioms CoreNoSurvivor.kN_first
#print axioms CoreNoSurvivor.cap_first
#print axioms CoreNoSurvivor.Outcome.start
#print axioms CoreNoSurvivor.later
#print axioms CoreNoSurvivor.rank_first
#print axioms CoreNoSurvivor.rank_second
#print axioms CoreNoSurvivor.worth_first
#print axioms CoreNoSurvivor.lean_first
#print axioms CoreNoSurvivor.adds_pos
#print axioms CoreNoSurvivor.adds_le
#print axioms CoreNoSurvivor.adds_demand
#print axioms CoreNoSurvivor.Givens
#print axioms CoreNoSurvivor.owner_floor
#print axioms CoreNoSurvivor.none_survives
#print axioms CoreNoSurvivor.triP
#print axioms CoreNoSurvivor.triD
#print axioms CoreNoSurvivor.triW
#print axioms CoreNoSurvivor.triP_regular
#print axioms CoreNoSurvivor.triP_lt
#print axioms CoreNoSurvivor.tri_cap
#print axioms CoreNoSurvivor.tri_base
#print axioms CoreNoSurvivor.tri_ok
#print axioms CoreNoSurvivor.tri_means
#print axioms CoreNoSurvivor.tri_exists
#print axioms CoreNoSurvivor.triM
#print axioms CoreNoSurvivor.tri_prod
#print axioms CoreNoSurvivor.triM_reg
#print axioms CoreNoSurvivor.triM_dem
#print axioms CoreNoSurvivor.adds_big
#print axioms CoreNoSurvivor.tri_givens
#print axioms CoreNoSurvivor.no_survivor_NEGATIVE
