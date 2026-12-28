/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreRuleKeepsItself
import CompleteLoopRiskRunsOut
import CoreTwoAnswers
import CoreTwoAnswersForever

/-!
# One ballot on the split of the levy and on new compute together

In the core each ballot changes one thing at one node: how the levy is split between claims and wages, or how much is invested in compute. Here one ballot may change both. Does an outcome of
the separate votes survive that? It does where a group that decides agrees on both questions. It can fail where two sides are both needed.

## PROVED

- `yBoth`, `moved_now`, `moved_next`: a joint change adds up from the two single ones, and it is the income at the moved plan. Nothing at the node reads the split when investment is worked out.
- `both_line`: whoever gains from a joint change has a gain in the sum of its two slopes, each times how far that ballot moves.
- `agree_survives`, `core_survives`: at a node where a group that decides agrees on both questions, no joint change is carried. "Agrees" is exact: the slope of the split goes one way for everybody in the group,
  and so does the slope of investment. All up, all down, or all zero. A group in which some are pulled one way and others not at all doesn't count. One household that decides alone always agrees with itself (`agrees_one`).
- `slopes_of_votes`: in every vote equilibrium in the band the choices are where the slopes say. The existence proof had only the converse. `package_small` is the tool: what gains at the margin gains.
- `alike_survive`: households in proportion, claims to labour, with one patience and one curvature. They agree on everything, so no joint change is carried anywhere.
- `no_levy_survives`: at a node with no levy a joint ballot is a ballot on investment, so nothing new is carried.
- `package_carries`: a group that decides has two sides, and what one side pays less of the levy the other pays more. If one more unit put into compute is worth more than its cost to the two sides together, a package is carried.
  This is Samuelson's rule for a public good. It is asked for that there is a levy at the node, that the most that is useful to invest is above what the floor on compute asks for, that not all of it is invested, and that the split is inside the menu.
- `no_package`: if that unit is worth no more than its cost to two members of opposite sides in every group that decides, no package with more compute is carried. If it is worth no less, none with less compute is.
- `steady`: when a plan that never changes is an outcome of best plans, with compute that wears out and is made good.

## NEGATIVE

- `package_NEGATIVE`: yearly numbers with no last date. Two owners who don't work, two workers without claims, one vote each, three votes needed. Owners want no more compute and workers want more, and neither side has three votes. So
  the plan never changes. At every node one ballot on both questions is carried, with all four for it: the workers take a little more of the levy, and more is invested.
- `package_proof`: the same economy with compute at a cost where the unit is worth just what it costs to the four together. There the outcome survives every joint ballot.

The example is not on a knife edge. It holds for every cost of compute from `4/5` to `3`. The level of technology follows from that cost, so that the return is worth a patience of `0.96`. Near `0.77` the owners' own slope is zero,
and below it the owners want more compute too, so the plan would not stand even with separate votes. These last two are by hand.

## Limits

- **Voters take prices, returns and capital as given**, as everywhere in the core. So a package need not be better for people in the end.
- **Whether some outcome survives joint ballots in every economy is OPEN.** With three people whose slopes point three ways, some majority gains from a package at every choice inside the menu. That is by hand.
- One node at a time. A package over several dates is not here.
- `package_carries` needs both sides in one group that decides. Where one side decides alone the first result applies if it agrees within itself.
- The example has a certain future. The general results hold with shocks and closures, and most of them with small loans.
- The separate votes stay the core's rule. Nothing here changes it.
-/

namespace CoreJointBallot

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich)
open CompleteLoopVoteNode CompleteLoopVoteTreeBounds
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever

universe u

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {sl : I → IHist S → ℝ} {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- Incomes when one ballot at a node sets the split to `τ` and the share of investment to `θ`. The split moves incomes at the node
only, and neither the cost of new compute nor what it adds later reads the split there. So the two changes add up. -/
noncomputable def yBoth (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S) (τ θ : ℝ)
    (j : I) (k : IHist S) : ℝ :=
  ySplit (W.full c) plain z a n τ j k + yInv (W.full c) plain z a n θ j k - W.y c z j k

open Classical in
/-- The plan after one ballot has set the split to `τ` and the share of investment to `θ` at `n`. Capital, claims and all other nodes'
choices stay. What compute there is next follows from the investment. -/
noncomputable def moved (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (n : IHist S) (τ θ : ℝ) : Plan (IHist S) :=
  fun m => if m = n then ![z n 0, capTh (W.full c) plain z n θ, τ, θ] else z m

omit [Fintype S] in
theorem par_ne {n m : IHist S} (h : (itree S).par n = some m) : m ≠ n := fun e => by
  have := (itree S).rank_par n m h; rw [e] at this; exact absurd this (Nat.succ_ne_self n.1).symm

omit [Fintype S] in
/-- **The joint change is the income at the moved plan (PROVED).** At the node itself, what a household gets from its claims and its
work at the moved plan is what it got before, with `yBoth` in the place of its income. Nothing at the node reads the split when
investment is worked out, so the two ballots don't disturb each other. -/
theorem moved_now (hK : ∀ k, 0 < kN (W.full c) plain z k) (n : IHist S) (τ θ : ℝ) (j : I) :
    W.r c (moved W c z n τ θ) n * ain (W.house c) j (a j) n + W.y c (moved W c z n τ θ) j n
      = W.r c z n * ain (W.house c) j (a j) n + yBoth W c z a n τ θ j n := by
  set z' := moved W c z n τ θ with hz'
  have e0 : z' n = ![z n 0, capTh (W.full c) plain z n θ, τ, θ] := ite_eq_left rfl
  have hp : ∀ m, (itree S).par n = some m → z' m = z m := fun m hm => ite_eq_right (par_ne hm)
  have ek : kN (W.full c) plain z' n = kN (W.full c) plain z n := by
    unfold kN
    rcases h : (W.full c).tr.par n with _ | m
    · rfl
    · show z' m 0 = z m 0; rw [hp m h]
  have ec : cap (W.full c) z' n = cap (W.full c) z n := by
    unfold CompleteLoopVoteTree.cap
    rcases h : (W.full c).tr.par n with _ | m
    · rfl
    · show z' m 1 = z m 1; rw [hp m h]
  have ey : yN (W.full c) plain z' n = yN (W.full c) plain z n := by unfold yN; rw [ek, ec]
  have er : rnN (W.full c) plain z' n = rnN (W.full c) plain z n := by unfold rnN; rw [ek, ec]
  have eb : baseN (W.full c) z' n = baseN (W.full c) z n := by unfold baseN; rw [ec]
  have et : topN (W.full c) plain z' n = topN (W.full c) plain z n := by
    unfold topN topUpN; rw [er, ey, ec, e0]; rfl
  have ei : iN (W.full c) plain z' n = spN (W.full c) plain z n θ := by
    unfold iN spN; rw [eb, et, e0]; rfl
  have h1 : z' n 2 = τ := by rw [e0]; rfl
  have hx : ain (W.house c) j (a j) n = xN (W.full c) plain z a n j * kN (W.full c) plain z n :=
    (div_mul_cancel₀ _ (hK n).ne').symm
  have hne : ¬ (W.full c).tr.par n = some n := fun e => par_ne e rfl
  unfold yBoth ySplit yInv
  rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne, hx]
  show capI (W.full c) plain z' n / kN (W.full c) plain z' n * _ + (W.full c).lab j n * wgN (W.full c) plain z' n
    = capI (W.full c) plain z n / kN (W.full c) plain z n * _
      + ((W.full c).lab j n * wgN (W.full c) plain z n + _ + ((W.full c).lab j n * wgN (W.full c) plain z n + _)
        - (W.full c).lab j n * wgN (W.full c) plain z n)
  have e2 : ∀ x X K : ℝ, 0 < K → X / K * (x * K) = X * x := fun x X K h => by field_simp
  rw [ek, e2 _ _ _ (hK n), e2 _ _ _ (hK n)]
  unfold capI wgN
  rw [ey, er, ei, ek, h1]
  unfold iN
  ring

omit [Fintype S] in
/-- **And at the next nodes (PROVED).** There the same holds when what is spent on new compute at those nodes is left out, since their own
votes set it. -/
theorem moved_next (hK : ∀ k, 0 < kN (W.full c) plain z k)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n) (n : IHist S) (τ θ : ℝ) (j : I) (s : S) :
    W.r c (moved W c z n τ θ) (ich n s) * ain (W.house c) j (a j) (ich n s) + W.y c (moved W c z n τ θ) j (ich n s)
        + xN (W.full c) plain z a (ich n s) j * iN (W.full c) plain (moved W c z n τ θ) (ich n s)
      = W.r c z (ich n s) * ain (W.house c) j (a j) (ich n s) + yBoth W c z a n τ θ j (ich n s)
        + xN (W.full c) plain z a (ich n s) j * iN (W.full c) plain z (ich n s) := by
  set z' := moved W c z n τ θ with hz'
  set k := ich n s with hk
  have hp : (W.full c).tr.par k = some n := ipar_ich n s
  have hkn : k ≠ n := (par_ne hp).symm
  have e0 : z' n = ![z n 0, capTh (W.full c) plain z n θ, τ, θ] := ite_eq_left rfl
  have e1 : z' k = z k := ite_eq_right hkn
  have ek : kN (W.full c) plain z' k = kN (W.full c) plain z k := by
    unfold kN; rw [hp]; show z' n 0 = z n 0; rw [e0]; rfl
  have ec' : cap (W.full c) z' k = capTh (W.full c) plain z n θ := by
    unfold CompleteLoopVoteTree.cap; rw [hp]; show z' n 1 = _; rw [e0]; rfl
  have ec : cap (W.full c) z k = capTh (W.full c) plain z n (z n 3) := by
    unfold CompleteLoopVoteTree.cap; rw [hp]; show z n 1 = _
    rw [hbuild n]; unfold capOut; exact ite_eq_left ⟨k, hp⟩
  have hx : ain (W.house c) j (a j) k = xN (W.full c) plain z a k j * kN (W.full c) plain z k :=
    (div_mul_cancel₀ _ (hK k).ne').symm
  unfold yBoth ySplit yInv
  rw [ite_eq_right hkn, ite_eq_right hkn, ite_eq_left hp, hx]
  show capI (W.full c) plain z' k / kN (W.full c) plain z' k * _ + (W.full c).lab j k * wgN (W.full c) plain z' k + _
    = capI (W.full c) plain z k / kN (W.full c) plain z k * _
      + ((W.full c).lab j k * wgN (W.full c) plain z k + _ + ((W.full c).lab j k * wgN (W.full c) plain z k + _)
        - (W.full c).lab j k * wgN (W.full c) plain z k) + _
  have e2 : ∀ x X K : ℝ, 0 < K → X / K * (x * K) = X * x := fun x X K h => by field_simp
  rw [ek, e2 _ _ _ (hK k), e2 _ _ _ (hK k)]
  unfold incN capI wgN yN rnN
  rw [ek, ec, ec', e1]
  ring

/-! ## What a joint change is worth -/

section Worth

variable {lbar M ch m0 : ℝ} {m : I → IHist S → ℝ}

/-- What another split is worth at the weights `m`. -/
theorem split_worth (n : IHist S) (τ : ℝ) (i : I) {N : ℕ} (hN : n.1 < N) :
    dsum N (fun k => m i k * (ySplit (W.full c) plain z a n τ i k - W.y c z i k))
      = (τ - z n 2) * (W.lam n * yN (W.full c) plain z n * (m i n * (W.lab i n - xN (W.full c) plain z a n i))) := by
  have hz0 : ∀ k, k ≠ n → ySplit (W.full c) plain z a n τ i k - W.y c z i k = 0 := fun k hkn => by
    unfold ySplit VInf.y; rw [ite_eq_right hkn]; ring
  rw [dsum_one hN _ fun k hkn => by rw [hz0 k hkn, mul_zero]]
  unfold ySplit VInf.y; rw [ite_eq_left rfl]
  show _ = _ * (W.lam n * _ * (_ * ((W.full c).lab i n - _)))
  rw [show W.lam n = (W.full c).lam n from rfl]; ring

/-- What another investment is worth at the weights `m` is at most its slope times the change. The proof is the one of
`CompleteLoopBorrowForever.invest_no_move_at`, for one household. -/
theorem invest_worth [Nonempty S] (hm : ∀ i k, 0 < m i k)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (howe : ∀ j n, -bef (W.full c).tr sl j n ≤ ain (fr (W.full c)) j (a j) n)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (i : I) :
    dsum (n.1 + 2) (fun k => m i k * (yInv (W.full c) plain z a n θ i k - W.y c z i k))
      ≤ (θ - z n 3) * ((topN (W.full c) plain z n - baseN (W.full c) z n) * dInvAt W c z a m n i) := by
  classical
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hk := kN_plain (V := W.full c) hr'
  have hsp := spN_plain (V := W.full c) hr'
  obtain ⟨hxe, -, -, -⟩ := marg_hold_plain (W := W) (c := c) (a := a) hband
  have hcpe := (nums_hold_plain (V := W.full c) hr').2
  have hie : iN (W.full c) ρ z = iN (W.full c) plain z := by funext m; unfold iN; rw [hsp]
  have hcte : capTh (W.full c) ρ z = capTh (W.full c) plain z := by
    funext m t; unfold capTh; rw [hsp]
  have hince : incN (W.full c) ρ z a = incN (W.full c) plain z a := by
    funext j k C; unfold incN; rw [hxe, hk]
  have hmpe : mpc (W.full c) ρ z = mpc (W.full c) plain z := by funext k; unfold mpc; rw [hk]
  have hmie : mInc (W.full c) ρ z a = mInc (W.full c) plain z a := by
    funext k j; unfold mInc; rw [hxe, hmpe]
  have hin : ∀ m, Inner (W.full c) m := fun m => inner_full m
  have hte : topN (W.full c) ρ z n = topN (W.full c) plain z n := topN_plain hr' (hin n)
  have hKp : ∀ m, 0 < kN (W.full c) plain z m := fun m => by rw [← hk]; exact kN_pos hfull z m
  have hJ0 : 0 ≤ topN (W.full c) plain z n - baseN (W.full c) z n := by
    rw [← hte]; exact sub_nonneg.mpr (base_le_top hfull hzB n)
  have hcap : ∀ m, z m 1 = capOut (W.full c) ρ z m := fun m => by rw [hcpe]; exact hbuild m
  have hspn : ∀ t, spN (W.full c) plain z n t
      = baseN (W.full c) z n + t * (topN (W.full c) plain z n - baseN (W.full c) z n) := fun t => by
    unfold spN; exact ite_eq_left (hin n)
  set g : IHist S → ℝ := fun k => yInv (W.full c) plain z a n θ i k - W.y c z i k with hgdef
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k e => (itree S).rank_par k n e
  have hzero : ∀ k, k ≠ n → ipar k ≠ some n → g k = 0 := fun k h1 h2 => by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_right h1, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h2)]
    ring
  change dsum (n.1 + 2) (fun k => m i k * g k) ≤ _
  rw [dsum_two (n := n) (by omega) _ fun k h1 h2 => by
    show _ * g k = 0
    rw [hzero k h1 h2, mul_zero]]
  have hgn : g n = xN (W.full c) plain z a n i
      * (iN (W.full c) plain z n - spN (W.full c) plain z n θ) := by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_left rfl, ite_eq_right (show ¬ (W.full c).tr.par n = some n from fun e => by
      have := hpar n e; omega)]
    ring
  have hgc : ∀ s, g (ich n s) = incN (W.full c) plain z a i (ich n s) (capTh (W.full c) plain z n θ)
      - incN (W.full c) plain z a i (ich n s) (capTh (W.full c) plain z n (z n 3)) := fun s => by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_right (show ich n s ≠ n from fun e => by
        have := congrArg Sigma.fst e; simp [ich] at this),
      ite_eq_left (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s)]
    ring
  have hmu : ∀ k, 0 < m i k := hm i
  set Jn := topN (W.full c) plain z n - baseN (W.full c) z n with hJn
  have hiN : iN (W.full c) plain z n - spN (W.full c) plain z n θ = (z n 3 - θ) * Jn := by
    unfold iN; rw [hspn, hspn]; ring
  rcases hJ0.eq_or_lt with hJ | hJ
  · have hct : capTh (W.full c) plain z n θ = capTh (W.full c) plain z n (z n 3) := by
      unfold capTh; rw [hspn, hspn, ← hJ]; ring
    rw [hgn, hiN, ← hJ]
    simp only [hgc, hct, sub_self, mul_zero, sum_const_zero, add_zero, zero_mul]
    exact le_rfl
  · have hle : ∀ s, m i (ich n s) * g (ich n s)
        ≤ m i (ich n s)
          * (mInc (W.full c) plain z a (ich n s) i * ((θ - z n 3) * Jn / W.bc)) := fun s => by
      refine mul_le_mul_of_nonneg_left ?_ (hmu _).le
      have := incL_le hfull hzB hl (by norm_num) hm0 (fun k => kFl_ge hfull hmK k) hcap
        (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s) (by rw [hte]; exact hJ) hθ i
        (howe i _)
      rw [hcte, hince, hmie, hte] at this
      rw [hgc]; exact this
    refine (add_le_add le_rfl (sum_le_sum fun s _ => hle s)).trans (le_of_eq ?_)
    rw [hgn, hiN]
    unfold dInvAt
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun s _ => ?_
      show _ = _ * (Jn * (m i (ich n s)
        * mInc (W.full c) plain z a (ich n s) i / W.bc))
      ring

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- What comes after the last date counted adds nothing. -/
theorem dsum_until {f : IHist S → ℝ} {N0 N : ℕ} (hf : ∀ n : IHist S, N0 ≤ n.1 → f n = 0) (h : N0 ≤ N) :
    dsum N f = dsum N0 f := CompleteLoopTreeGain.dsum_stop hf h

/-- **What a joint change is worth to one household (PROVED).** Whoever gains from it has a gain in the sum of the two slopes, each times
how far that ballot moves. -/
theorem both_line [Nonempty S] (hA : AllocF W sl c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S) {τ θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (i : I) (h : GainsF W sl c z a i n (yBoth W c z a n τ θ)) :
    0 < (τ - z n 2) * (W.lam n * yN (W.full c) plain z n * dSplit (W.full c) plain z a n i)
      + (θ - z n 3) * ((topN (W.full c) plain z n - baseN (W.full c) z n) * W.dInv c plain z a n i) := by
  have hpar : ∀ k : IHist S, n.1 + 2 ≤ k.1 → k ≠ n ∧ ¬ (W.full c).tr.par k = some n := fun k hk =>
    ⟨fun e => by rw [e] at hk; omega, fun e => by have := (itree S).rank_par k n e; change k.1 = n.1 + 1 at this; omega⟩
  have hmu : ∀ i k, 0 < mu (W.full c) plain z a i k := fun j k =>
    mul_pos (mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k)) (Real.rpow_pos_of_pos (hA.pos j k) _)
  have h1 := gainF_pos hA hfull.σ_gt_one (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
    hfull.kap_open (N0 := n.1 + 2) (fun k hk => by
      obtain ⟨h1, h2⟩ := hpar k hk
      unfold yBoth ySplit yInv VInf.y
      rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2]; ring) h
  have e : (fun k => mu (W.full c) plain z a i k * (yBoth W c z a n τ θ i k - W.y c z i k))
      = fun k => mu (W.full c) plain z a i k * (ySplit (W.full c) plain z a n τ i k - W.y c z i k)
        + mu (W.full c) plain z a i k * (yInv (W.full c) plain z a n θ i k - W.y c z i k) := by
    funext k; unfold yBoth; ring
  rw [e, CompleteLoopTreeGain.dsum_add, split_worth n τ i (by omega)] at h1
  have h2 := invest_worth hmu hA.build (oweF_le hA hfull) hfull hl hm0 hmK hzB hband n hθ i
  exact h1.trans_le (add_le_add le_rfl h2)

end Worth

/-! ## When some group agrees on both questions -/

section Agree

variable {lbar M ch m0 : ℝ}

/-- All in the group are pulled the same way by a number each has: all up, all down, or all not at all. A group in which some are pulled one
way and others not at all doesn't count. -/
def OneWay (D : Finset I) (f : I → ℝ) : Prop := (∀ i ∈ D, 0 < f i) ∨ (∀ i ∈ D, f i < 0) ∨ ∀ i ∈ D, f i = 0

/-- **The group agrees on both questions**: the slope of the split goes one way for all of them, and so does the slope of investment. -/
def Agrees (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S) (D : Finset I) : Prop :=
  OneWay D (dSplit (W.full c) plain z a n) ∧ OneWay D (W.dInv c plain z a n)

/-- One person always agrees with itself. -/
theorem agrees_one (n : IHist S) (i : I) : Agrees W c z a n {i} := by
  have h : ∀ f : I → ℝ, OneWay {i} f := fun f => by
    unfold OneWay; simp only [mem_singleton, forall_eq]
    rcases lt_trichotomy (f i) 0 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  exact ⟨h _, h _⟩

/-- **The separate votes survive a joint ballot when a group that decides agrees (PROVED).** Loans up to small limits are allowed. -/
theorem agree_survives [Nonempty S] (hA : AllocF W sl c z a) (hs : SlopesF W c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) {n : IHist S} {D : Finset I}
    (hD : VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota D)
    (hag : Agrees W c z a n D) {τ θ : ℝ} (hτ : τ ∈ Set.Icc (W.lo n) (W.hi n)) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ¬ MovesF W sl c z a n (yBoth W c z a n τ θ) := by
  rintro ⟨G, hG, hg⟩
  obtain ⟨i, hi, hiD⟩ := CoreRuleKeepsItself.decisive_meet
    ((W.rl n).weights_nonneg _ fun j => le_max_left _ _) (W.keep.quota hfull.quota n) hG hD
  have h1 := both_line hA hfull hl hm0 hmK hzB hband n (τ := τ) hθ i (hg i hi)
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hy : 0 < yN (W.full c) plain z n := by
    unfold yN; rw [← kN_plain (V := W.full c) hr']; exact yN_pos hfull hzB n
  have hJ : 0 ≤ topN (W.full c) plain z n - baseN (W.full c) z n := by
    rw [← topN_plain hr' (inner_full n)]; exact sub_nonneg.mpr (base_le_top hfull hzB n)
  -- each of the two parts is no gain for `i`
  have line : ∀ (x x0 lo hi A : ℝ) (f : I → ℝ), 0 ≤ A → x ∈ Set.Icc lo hi → OneWay D f →
      (0 < A → (∀ i ∈ D, 0 < f i) → x0 = hi) → (0 < A → (∀ i ∈ D, f i < 0) → x0 = lo) →
      (x - x0) * (A * f i) ≤ 0 := fun x x0 lo hi A f hA hx hf h1 h2 => by
    rcases hA.eq_or_lt with hA | hA
    · rw [← hA]; simp
    rcases hf with hf | hf | hf
    · rw [h1 hA hf]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (mul_pos hA (hf i hiD)).le
    · rw [h2 hA hf]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (mul_neg_of_pos_of_neg hA (hf i hiD)).le
    · rw [hf i hiD]; simp
  have hlam : 0 ≤ W.lam n := hfull.lam_nonneg n
  have h2 := line τ (z n 2) (W.lo n) (W.hi n) _ _ (mul_nonneg hlam hy.le) hτ hag.1
    (fun hA h => hs.split_up n D (pos_of_mul_pos_left hA hy.le) hD h)
    (fun hA h => hs.split_down n D (pos_of_mul_pos_left hA hy.le) hD h)
  have h3 := line θ (z n 3) 0 1 _ _ hJ hθ hag.2 (fun hA h => hs.invest_up n D hA hD h)
    (fun hA h => hs.invest_down n D hA hD h)
  linarith

end Agree

/-! ## A small change that gains at the margin gains -/

section Small

/-- **From the margin to a gain (PROVED).** Incomes move along a line of changes that stop after some date. When the change at the start of
the line is worth something at a household's own marginal utility, every small enough change is a gain for it. It keeps its plan of claims and eats
the difference. -/
theorem gain_small (hA : AllocF W sl c z a) (hσ : ∀ j, 1 < W.σ j) {j : I} (n : IHist S)
    {N0 : ℕ} {g : ℝ → IHist S → ℝ} {d : IHist S → ℝ} (h0 : ∀ t k, N0 ≤ k.1 → g t k = 0) (hg0 : ∀ k, g 0 k = 0)
    (hd : ∀ k, HasDerivWithinAt (fun t => g t k) (d k) (Set.Ioi 0) 0)
    (hw : 0 < dsum N0 fun k => mu (W.full c) plain z a j k * d k) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y', (∀ k, y' j k = W.y c z j k + g t k) → GainsF W sl c z a j n y' := by
  classical
  set C : IHist S → ℝ := cN (W.house c) (W.r c z) (W.y c z) j (a j) with hC
  have hCp : ∀ k, 0 < C k := hA.pos j
  set F : ℝ → ℝ := fun t => dsum N0 fun k => (W.house c).π j k * crraUtility (W.σ j) (C k + g t k) with hF
  have hF' : HasDerivWithinAt F (dsum N0 fun k => mu (W.full c) plain z a j k * d k) (Set.Ioi 0) 0 := by
    refine HasDerivWithinAt.fun_sum fun t _ => HasDerivWithinAt.fun_sum fun v _ => ?_
    set k : IHist S := ⟨t, v⟩
    have e1 : HasDerivWithinAt (fun t => C k + g t k) (d k) (Set.Ioi 0) 0 := (hd k).const_add _
    have e2 := (CompleteLoopTreeRange.crra_deriv (σ := W.σ j) (h1 := (hσ j).ne') (x := C k + g 0 k) (by rw [hg0, add_zero]; exact hCp k)).comp_hasDerivWithinAt (0 : ℝ) e1
    refine (e2.const_mul ((W.house c).π j k)).congr_deriv ?_
    rw [hg0, add_zero]
    show _ * (C k ^ (-W.σ j) * d k) = _
    rw [← mul_assoc]; rfl
  have hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), F 0 < F t := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).1 hF'
    filter_upwards [h1.eventually_const_lt hw, self_mem_nhdsWithin] with t ht ht0
    have ht0 : (0 : ℝ) < t := ht0
    rw [slope_def_field, sub_zero] at ht
    linarith [(div_pos_iff_of_pos_right ht0).1 ht]
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k, 0 < C k + g t k := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ T ∈ range N0, ∀ v : Fin T → S, 0 < C ⟨T, v⟩ + g t ⟨T, v⟩ := by
      rw [eventually_all_finset]
      refine fun T _ => eventually_all.2 fun v => ?_
      have h2 := ((hd ⟨T, v⟩).const_add (C ⟨T, v⟩)).continuousWithinAt.tendsto
      exact h2.eventually_const_lt (by rw [hg0, add_zero]; exact hCp _)
    filter_upwards [h1] with t ht k
    by_cases hk : k.1 < N0
    · exact ht k.1 (mem_range.2 hk) k.2
    · rw [h0 t k (by omega), add_zero]; exact hCp k
  filter_upwards [hup, hpos] with t h1 h2 y' hy
  have hc : ∀ k, cN (W.house c) (W.r c z) y' j (a j) k = C k + g t k := fun k => by
    rw [hC]; unfold cN; rw [hy]; ring
  refine ⟨a j, hA.limits j, fun _ _ => rfl, fun k => by rw [hc]; exact h2 k, F t - F 0, sub_pos.2 h1, ?_⟩
  refine (eventually_ge_atTop N0).frequently.mono fun N hN => ?_
  have e1 : valN (W.at c z y') 0 j (a j) N = dsum N fun k => (W.house c).π j k * crraUtility (W.σ j) (C k + g t k) :=
    dsum_congr fun k _ => by
      show _ * CompleteLoopTreeRangeInfinite.crraE _ (cN (W.house c) (W.r c z) y' j (a j) k) = _
      rw [hc, CompleteLoopTreeRangeInfinite.crraE_eq (h2 k)]; rfl
  have e2 : valN (W.at c z (W.y c z)) 0 j (a j) N = dsum N fun k => (W.house c).π j k * crraUtility (W.σ j) (C k + g 0 k) :=
    dsum_congr fun k _ => by
      show _ * CompleteLoopTreeRangeInfinite.crraE _ (cN (W.house c) (W.r c z) (W.y c z) j (a j) k) = _
      rw [hg0, add_zero, CompleteLoopTreeRangeInfinite.crraE_eq (hCp k)]; rfl
  have e3 : dsum N (fun k => (W.house c).π j k * crraUtility (W.σ j) (C k + g t k)
      - (W.house c).π j k * crraUtility (W.σ j) (C k + g 0 k)) = F t - F 0 := by
    rw [dsum_until (N0 := N0) (fun k hk => by rw [h0 t k hk, hg0]; ring) hN]
    simp only [hF]; unfold dsum; simp only [sum_sub_distrib]
  have e4 : dsum N (fun k => (W.house c).π j k * crraUtility (W.σ j) (C k + g t k)
      - (W.house c).π j k * crraUtility (W.σ j) (C k + g 0 k)) = valN (W.at c z y') 0 j (a j) N
      - valN (W.at c z (W.y c z)) 0 j (a j) N := by
    rw [e1, e2]; unfold dsum; simp only [sum_sub_distrib]
  linarith

end Small


/-! ## Packages -/

section Package

variable {lbar M ch m0 : ℝ}

/-- How far investment can be moved at a node: the most that is useful less what the floor asks for. -/
noncomputable def room (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (n : IHist S) : ℝ :=
  topN (W.full c) plain z n - baseN (W.full c) z n

omit [Fintype S] in
theorem sp_eq (n : IHist S) [Nonempty S] (t : ℝ) : spN (W.full c) plain z n t = baseN (W.full c) z n + t * room W c z n := by
  unfold spN; exact ite_eq_left (inner_full n)

omit [Fintype S] in
/-- How a household's income at a next node moves with the share of investment, at the share in force. -/
theorem inc_deriv [Nonempty S] (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (n : IHist S) (s : S) (j : I) (hJ : 0 < room W c z n) {v : ℝ} (h1 : 0 < v → z n 3 < 1) (h0 : v < 0 → 0 < z n 3) :
    HasDerivWithinAt (fun t => incN (W.full c) plain z a j (ich n s) (capTh (W.full c) plain z n (z n 3 + t * v))
      - incN (W.full c) plain z a j (ich n s) (capTh (W.full c) plain z n (z n 3)))
      (v * (room W c z n * (mInc (W.full c) plain z a (ich n s) j / W.bc))) (Set.Ioi 0) 0 := by
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hin : Inner (W.full c) n := inner_full n
  have hp : (W.full c).tr.par (ich n s) = some n := ipar_ich n s
  set k := ich n s
  set K := kN (W.full c) plain z k with hKd
  have hKn : K = z n 0 := by rw [hKd]; unfold kN; rw [hp]; rfl
  have hK : 0 < K := by rw [hKn]; exact (hfull.ψ_pos n).trans_le (hband n).1
  have hhold : hold (fun _ => m0) M n (z n 0) = z n 0 := by
    unfold hold; rw [min_eq_left (hband n).2, max_eq_right (hband n).1]
  have hte : topN (W.full c) (hold (fun _ => m0) M) z n = topN (W.full c) plain z n := topN_plain hr' hin
  have hsp := spN_plain (V := W.full c) hr'
  have hdem : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < capTh (W.full c) plain z n θ ∧ capTh (W.full c) plain z n θ ≤ W.prod.D K := fun θ hθ => by
    have := capTh_dem hfull hzB hin (by rw [hte]; exact hJ) hθ
    unfold capTh at this ⊢
    rw [hsp, hhold, ← hKn] at this
    exact this
  set C0 := capTh (W.full c) plain z n (z n 3) with hC0
  have hC0p := (hdem _ (hzB n).2.2.2).1
  have hcap : CompleteLoopVoteTree.cap (W.full c) z k = C0 := by
    unfold CompleteLoopVoteTree.cap; rw [hp]; show z n 1 = _; rw [hbuild n]; unfold capOut; exact ite_eq_left hin
  have hcth : ∀ t, capTh (W.full c) plain z n (z n 3 + t * v) = C0 + t * (v * room W c z n / W.bc) := fun t => by
    rw [hC0]; unfold capTh; rw [sp_eq, sp_eq]
    show _ + _ / W.bc = _ + _ / W.bc + _
    ring
  set u := v * room W c z n / W.bc with hu
  -- the smooth function that income follows where compute is short
  set H : ℝ → ℝ := fun C => xN (W.full c) plain z a k j * ((W.prod.α - z k 2 * W.lam k) * (W.prod.bs K * C ^ W.prod.g)
      + (W.prod.γ * (W.prod.bs K * C ^ W.prod.g) - W.prod.uc * C))
    + W.lab j k * ((W.prod.ω - (1 - z k 2) * W.lam k) * (W.prod.bs K * C ^ W.prod.g)) with hH
  have hinc : ∀ C, 0 < C → C ≤ W.prod.D K → incN (W.full c) plain z a j k C = H C := fun C hC hD => by
    unfold incN
    rw [show (W.full c).prod = W.prod from rfl, ← hKd, show W.prod.rn C K = _ from hfull.mreg.rn_eq hC hK, show min ((W.full c).prod.D K) C = C from min_eq_right hD,
      show (W.full c).prod.Y C K = W.prod.bs K * C ^ W.prod.g from hfull.mreg.Y_binding hC hK hD,
      show W.prod.Y C K = W.prod.bs K * C ^ W.prod.g from hfull.mreg.Y_binding hC hK hD]
    simp only [hH]; rfl
  have hY : HasDerivAt (fun t : ℝ => W.prod.bs K * (C0 + t * u) ^ W.prod.g)
      (W.prod.bs K * (u * W.prod.g * C0 ^ (W.prod.g - 1))) 0 := by
    have e : HasDerivAt (fun t : ℝ => C0 + t * u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add C0
    have := (e.rpow_const (p := W.prod.g) (Or.inl (by simpa using hC0p.ne'))).const_mul (W.prod.bs K)
    simpa using this
  have hL : HasDerivAt (fun t : ℝ => C0 + t * u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const u).const_add C0
  have hD : HasDerivAt (fun t => H (C0 + t * u) - H C0) (v * (room W c z n * (mInc (W.full c) plain z a k j / W.bc))) 0 := by
    have := ((((hY.const_mul (W.prod.α - z k 2 * W.lam k)).add ((hY.const_mul W.prod.γ).sub (hL.const_mul W.prod.uc))).const_mul
      (xN (W.full c) plain z a k j)).add ((hY.const_mul (W.prod.ω - (1 - z k 2) * W.lam k)).const_mul (W.lab j k))).sub_const (H C0)
    refine this.congr_deriv ?_
    unfold mInc mpc
    rw [hcap, ← hKd, hu]
    show _ = v * (room W c z n * ((xN (W.full c) plain z a k j * ((W.prod.α - z k 2 * W.lam k) * (W.prod.g * (W.prod.bs K * C0 ^ (W.prod.g - 1)))
      + (W.prod.γ * (W.prod.g * (W.prod.bs K * C0 ^ (W.prod.g - 1))) - W.prod.uc))
      + W.lab j k * ((W.prod.ω - (1 - z k 2) * W.lam k) * (W.prod.g * (W.prod.bs K * C0 ^ (W.prod.g - 1))))) / W.bc))
    ring
  have hz3 := (hzB n).2.2.2
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), z n 3 + t * v ∈ Set.Icc (0 : ℝ) 1 := by
    have hcont : Tendsto (fun t : ℝ => z n 3 + t * v) (𝓝[>] 0) (𝓝 (z n 3)) := by
      have : Continuous fun t : ℝ => z n 3 + t * v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rcases lt_trichotomy v 0 with hv | hv | hv
    · filter_upwards [hcont.eventually_const_lt (h0 hv), self_mem_nhdsWithin] with t ht ht0
      exact ⟨ht.le, by linarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < t from ht0) hv, hz3.2]⟩
    · exact Eventually.of_forall fun t => by rw [hv, mul_zero, add_zero]; exact hz3
    · filter_upwards [hcont.eventually_lt_const (h1 hv), self_mem_nhdsWithin] with t ht ht0
      exact ⟨by linarith [mul_pos (show (0 : ℝ) < t from ht0) hv, hz3.1], ht.le⟩
  refine hD.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hev] with t ht
    obtain ⟨h3, h4⟩ := hdem _ ht
    rw [hinc _ h3 h4, hinc _ hC0p (hdem _ hz3).2, hcth]
  · rw [zero_mul, add_zero, zero_mul, add_zero]; ring

/-- **A package that gains at the margin gains (PROVED).** The split moves at the speed `s` and the share of investment at the speed `v`. A household for whom
the slopes add up to more than zero gains from every small enough step. -/
theorem package_small [Nonempty S] (hA : AllocF W sl c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    (n : IHist S) {s v : ℝ} (hJ : v ≠ 0 → 0 < room W c z n) (h1 : 0 < v → z n 3 < 1) (h0 : v < 0 → 0 < z n 3) {i : I}
    (hg : 0 < s * (W.lam n * yN (W.full c) plain z n * dSplit (W.full c) plain z a n i) + v * (room W c z n * W.dInv c plain z a n i)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), GainsF W sl c z a i n (yBoth W c z a n (z n 2 + t * s) (z n 3 + t * v)) := by
  classical
  set g : ℝ → IHist S → ℝ := fun t k => yBoth W c z a n (z n 2 + t * s) (z n 3 + t * v) i k - W.y c z i k with hgd
  have hnp : ¬ (W.full c).tr.par n = some n := fun e => par_ne e rfl
  have g1 : ∀ t, g t n = t * (s * (W.lam n * yN (W.full c) plain z n * (W.lab i n - xN (W.full c) plain z a n i))
      - v * (room W c z n * xN (W.full c) plain z a n i)) := fun t => by
    simp only [hgd]; unfold yBoth ySplit yInv VInf.y
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hnp]
    unfold iN; rw [sp_eq, sp_eq]
    show _ + _ * (W.lam n * _) * (W.lab i n - _) + (_ + _) - _ - _ = _
    ring
  have g2 : ∀ t q, g t (ich n q) = incN (W.full c) plain z a i (ich n q) (capTh (W.full c) plain z n (z n 3 + t * v))
      - incN (W.full c) plain z a i (ich n q) (capTh (W.full c) plain z n (z n 3)) := fun t q => by
    have hq : (W.full c).tr.par (ich n q) = some n := ipar_ich n q
    simp only [hgd]; unfold yBoth ySplit yInv VInf.y
    rw [ite_eq_right (par_ne hq).symm, ite_eq_right (par_ne hq).symm, ite_eq_left hq]; ring
  have g3 : ∀ t k, k ≠ n → ¬ (W.full c).tr.par k = some n → g t k = 0 := fun t k h2 h3 => by
    simp only [hgd]; unfold yBoth ySplit yInv VInf.y
    rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h3]; ring
  have hsn : ∀ k : IHist S, (W.full c).tr.par k = some n → ∃ q, k = ich n q := fun k hk => by
    obtain ⟨q, hq⟩ := CompleteLoopTreeRangeInfinite.ich_of_par (show (itree S).par k = some n from hk)
    exact ⟨q, hq⟩
  set d : IHist S → ℝ := fun k => if k = n then s * (W.lam n * yN (W.full c) plain z n * (W.lab i n - xN (W.full c) plain z a n i))
      - v * (room W c z n * xN (W.full c) plain z a n i)
    else if (W.full c).tr.par k = some n then v * (room W c z n * (mInc (W.full c) plain z a k i / W.bc)) else 0 with hd
  have hder : ∀ k, HasDerivWithinAt (fun t => g t k) (d k) (Set.Ioi 0) 0 := fun k => by
    by_cases h2 : k = n
    · subst h2
      simp only [hd, g1, ↓reduceIte]
      exact (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const _ : HasDerivAt _ _ _).hasDerivWithinAt
    by_cases h3 : (W.full c).tr.par k = some n
    · obtain ⟨q, rfl⟩ := hsn k h3
      simp only [hd, g2]
      rw [ite_eq_right h2, ite_eq_left h3]
      by_cases hv : v = 0
      · subst hv; simp only [mul_zero, add_zero, sub_self, zero_mul]; exact hasDerivWithinAt_const _ _ _
      · exact inc_deriv hA.build hfull hzB hband n q i (hJ hv) h1 h0
    · simp only [hd]; rw [ite_eq_right h2, ite_eq_right h3]
      simp only [g3 _ k h2 h3]; exact hasDerivWithinAt_const _ _ _
  have hw : 0 < dsum (n.1 + 2) fun k => mu (W.full c) plain z a i k * d k := by
    rw [dsum_two (n := n) (by omega) _ fun k h2 h3 => by
      simp only [hd]; rw [ite_eq_right h2, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h3), mul_zero]]
    refine hg.trans_le (le_of_eq ?_)
    have e1 : d n = s * (W.lam n * yN (W.full c) plain z n * (W.lab i n - xN (W.full c) plain z a n i))
      - v * (room W c z n * xN (W.full c) plain z a n i) := by simp only [hd, ↓reduceIte]
    have e2 : ∀ q, d (ich n q) = v * (room W c z n * (mInc (W.full c) plain z a (ich n q) i / W.bc)) := fun q => by
      have hq : (W.full c).tr.par (ich n q) = some n := ipar_ich n q
      simp only [hd]; rw [ite_eq_right (par_ne hq).symm, ite_eq_left hq]
    simp only [e1, e2]
    have e3 : ∑ q, mu (W.full c) plain z a i (ich n q) * (v * (room W c z n * (mInc (W.full c) plain z a (ich n q) i / W.bc)))
        = v * (room W c z n * ∑ q, mu (W.full c) plain z a i (ich n q) * mInc (W.full c) plain z a (ich n q) i / W.bc) := by
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun q _ => by ring
    rw [e3]
    unfold dSplit VInf.dInv
    show _ * (_ * (_ * (W.lab i n - _))) + _ = _
    ring
  have h3 := gain_small hA hfull.σ_gt_one n (N0 := n.1 + 2) (g := g) (d := d) (fun t k hk => ?_) (fun k => ?_) hder hw
  · filter_upwards [h3] with t ht
    exact ht _ fun k => by simp only [hgd]; ring
  · refine g3 t k (fun e => by rw [e] at hk; omega) fun e => ?_
    have := (itree S).rank_par k n e; change k.1 = n.1 + 1 at this; omega
  · by_cases h2 : k = n
    · rw [h2, g1, zero_mul]
    by_cases h3 : (W.full c).tr.par k = some n
    · obtain ⟨q, rfl⟩ := hsn k h3
      rw [g2, zero_mul, add_zero, sub_self]
    · exact g3 0 k h2 h3

omit [Fintype S] in
/-- A joint change that leaves investment alone is a change of the split. -/
theorem both_split (n : IHist S) (τ : ℝ) : yBoth W c z a n τ (z n 3) = ySplit (W.full c) plain z a n τ := by
  funext j k; unfold yBoth yInv VInf.y iN; rw [sub_self, sub_self]; simp

omit [Fintype S] in
/-- A joint change that leaves the split alone is a change of investment. -/
theorem both_inv (n : IHist S) (θ : ℝ) : yBoth W c z a n (z n 2) θ = yInv (W.full c) plain z a n θ := by
  funext j k; unfold yBoth ySplit VInf.y; simp

/-- **Votes put the choices where the slopes say (PROVED).** In every vote equilibrium in the band, when a group that decides is pulled one way, the
choice is at that end already. The converse of what the existence proof uses. -/
theorem slopes_of_votes [Nonempty S] (hv : VoteEqF W sl c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) : SlopesF W c z a := by
  have hA := hv.toAllocF
  have hy : ∀ n, 0 < yN (W.full c) plain z n := fun n => by
    unfold yN; rw [← kN_plain (V := W.full c) fun n _ => hband n]; exact yN_pos hfull hzB n
  have near : ∀ x lo hi v : ℝ, x ∈ Set.Icc lo hi → (0 < v → x < hi) → (v < 0 → lo < x) →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t * v ∈ Set.Icc lo hi := fun x lo hi v hx h1 h0 => by
    have hcont : Tendsto (fun t : ℝ => x + t * v) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + t * v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rcases lt_trichotomy v 0 with hv | hv | hv
    · filter_upwards [hcont.eventually_const_lt (h0 hv), self_mem_nhdsWithin] with t ht ht0
      exact ⟨ht.le, by linarith [mul_neg_of_pos_of_neg (show (0 : ℝ) < t from ht0) hv, hx.2]⟩
    · exact Eventually.of_forall fun t => by rw [hv, mul_zero, add_zero]; exact hx
    · filter_upwards [hcont.eventually_lt_const (h1 hv), self_mem_nhdsWithin] with t ht ht0
      exact ⟨by linarith [mul_pos (show (0 : ℝ) < t from ht0) hv, hx.1], ht.le⟩
  have split : ∀ n G s, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
      (0 < s → z n 2 < W.hi n) → (s < 0 → W.lo n < z n 2) →
      ¬ ∀ i ∈ G, 0 < s * (W.lam n * yN (W.full c) plain z n * dSplit (W.full c) plain z a n i) := fun n G s hG h1 h0 h => by
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ G, GainsF W sl c z a i n (yBoth W c z a n (z n 2 + t * s) (z n 3 + t * 0)) :=
      (eventually_all_finset G).2 fun i hi => package_small hA hfull hzB hband n (fun h => absurd rfl h) (fun h => absurd h (lt_irrefl _))
        (fun h => absurd h (lt_irrefl _)) (by rw [zero_mul, add_zero]; exact h i hi)
    obtain ⟨t, h3, h4⟩ := (h2.and (near _ _ _ s (hA.split_mem n) h1 h0)).exists
    refine hv.split_unbeaten n _ h4 ⟨G, hG, fun i hi => ?_⟩
    have := h3 i hi
    rwa [mul_zero, add_zero, both_split] at this
  have inv : ∀ n G v, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G → 0 < room W c z n →
      (0 < v → z n 3 < 1) → (v < 0 → 0 < z n 3) →
      ¬ ∀ i ∈ G, 0 < v * (room W c z n * W.dInv c plain z a n i) := fun n G v hG hJ h1 h0 h => by
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ G, GainsF W sl c z a i n (yBoth W c z a n (z n 2 + t * 0) (z n 3 + t * v)) :=
      (eventually_all_finset G).2 fun i hi => package_small hA hfull hzB hband n (fun _ => hJ) h1 h0
        (by rw [zero_mul, zero_add]; exact h i hi)
    obtain ⟨t, h3, h4⟩ := (h2.and (near _ _ _ v (hA.share_mem n) h1 h0)).exists
    refine hv.invest_unbeaten n _ h4 ⟨G, hG, fun i hi => ?_⟩
    have := h3 i hi
    rwa [mul_zero, add_zero, both_inv] at this
  constructor
  · intro n G hl hG h
    by_contra hne
    exact split n G 1 hG (fun _ => lt_of_le_of_ne (hA.split_mem n).2 hne) (fun h => absurd h (by norm_num))
      fun i hi => by rw [one_mul]; exact mul_pos (mul_pos hl (hy n)) (h i hi)
  · intro n G hl hG h
    by_contra hne
    exact split n G (-1) hG (fun h => absurd h (by norm_num)) (fun _ => lt_of_le_of_ne (hA.split_mem n).1 (Ne.symm hne))
      fun i hi => mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg (mul_pos hl (hy n)) (h i hi))
  · intro n G hJ hG h
    by_contra hne
    exact inv n G 1 hG hJ (fun _ => lt_of_le_of_ne (hA.share_mem n).2 hne) (fun h => absurd h (by norm_num))
      fun i hi => by rw [one_mul]; exact mul_pos hJ (h i hi)
  · intro n G hJ hG h
    by_contra hne
    exact inv n G (-1) hG hJ (fun h => absurd h (by norm_num)) (fun _ => lt_of_le_of_ne (hA.share_mem n).1 (Ne.symm hne))
      fun i hi => mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg hJ (h i hi))

end Package


/-! ## Two sides that are both needed -/

section TwoSides

variable {lbar M ch m0 : ℝ}

/-- What one more unit of goods put into compute at a node is worth to a household, in goods at that node. -/
noncomputable def worth (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S) (j : I) : ℝ :=
  W.dInv c plain z a n j / mu (W.full c) plain z a j n

/-- What a household's part of the levy falls by, for each unit that moves from wages to claims. -/
noncomputable def lean (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) (n : IHist S) (j : I) : ℝ :=
  W.lab j n - xN (W.full c) plain z a n j

theorem mu_pos' (hA : AllocF W sl c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (j : I) (n : IHist S) :
    0 < mu (W.full c) plain z a j n :=
  mul_pos (mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos n)) (Real.rpow_pos_of_pos (hA.pos j n) _)

omit [Fintype S] in
theorem out_pos (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S) : 0 < yN (W.full c) plain z n := by
  unfold yN; rw [← kN_plain (V := W.full c) fun n _ => hband n]; exact yN_pos hfull hzB n

omit [Fintype S] in
theorem inside {x lo hi : ℝ} (v : ℝ) (h1 : lo < x) (h2 : x < hi) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t * v ∈ Set.Icc lo hi := by
  have hcont : Tendsto (fun t : ℝ => x + t * v) (𝓝[>] 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t * v := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hcont.eventually_const_lt h1, hcont.eventually_lt_const h2] with t h3 h4
  exact ⟨h3.le, h4.le⟩

/-- **A package gains for everybody where new compute is worth more than it costs to the two sides together (PROVED).** In a group everybody is on one of two sides.
Those on the first side gain `e` for each unit of the levy that moves to claims, and those on the second lose `e`. One more unit put into compute is worth
at least `v1` to each on the first side and `v2` to each on the second, its cost counted, and `v1 + v2` is above zero. There is a levy, new compute can still be used and is not at the most, and
the split is not at an end of the menu. Then some change of both together, with more compute than now, is a gain for everybody in the group. When compute is worth more to the first side, that side takes more of the levy. -/
theorem package_gains [Nonempty S] (hA : AllocF W sl c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    {n : IHist S} {G : Finset I} (hlam : 0 < W.lam n) (hJ : 0 < room W c z n) (hθ : z n 3 < 1) (hτ : W.lo n < z n 2 ∧ z n 2 < W.hi n)
    {e v1 v2 : ℝ} (he : 0 < e) (hv : 0 < v1 + v2)
    (hside : ∀ i ∈ G, (lean W c z a n i = e ∧ v1 ≤ worth W c z a n i) ∨ (lean W c z a n i = -e ∧ v2 ≤ worth W c z a n i)) :
    ∃ τ ∈ Set.Icc (W.lo n) (W.hi n), ∃ θ ∈ Set.Icc (0 : ℝ) 1, z n 3 < θ ∧ (v2 < v1 → τ < z n 2) ∧
      ∀ i ∈ G, GainsF W sl c z a i n (yBoth W c z a n τ θ) := by
  have hy := out_pos hfull hzB hband n
  have hly : 0 < W.lam n * yN (W.full c) plain z n := mul_pos hlam hy
  set L := W.lam n * yN (W.full c) plain z n with hL
  set R := room W c z n
  -- the split pays the first side half the difference
  set s := R * (v2 - v1) / (2 * L * e) with hs
  have hse : s * L * e = R * (v2 - v1) / 2 := by rw [hs]; field_simp
  have hev : ∀ i ∈ G, 0 < s * (L * dSplit (W.full c) plain z a n i) + 1 * (R * W.dInv c plain z a n i) := fun i hi => by
    have hm := mu_pos' hA hfull i n
    have e1 : dSplit (W.full c) plain z a n i = mu (W.full c) plain z a i n * lean W c z a n i := rfl
    have e2 : W.dInv c plain z a n i = mu (W.full c) plain z a i n * worth W c z a n i := by
      unfold worth; rw [mul_div_cancel₀ _ hm.ne']
    rw [e1, e2]
    have e3 : s * (L * (mu (W.full c) plain z a i n * lean W c z a n i)) + 1 * (R * (mu (W.full c) plain z a i n * worth W c z a n i))
        = mu (W.full c) plain z a i n * (s * L * lean W c z a n i + R * worth W c z a n i) := by ring
    rw [e3]
    refine mul_pos hm ?_
    have hp := mul_pos hJ hv
    rcases hside i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h3 := mul_le_mul_of_nonneg_left h2 hJ.le
      rw [h1, hse]; linarith
    · have h3 := mul_le_mul_of_nonneg_left h2 hJ.le
      rw [h1, mul_neg, hse]; linarith
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ G, GainsF W sl c z a i n (yBoth W c z a n (z n 2 + t * s) (z n 3 + t * 1)) :=
    (eventually_all_finset G).2 fun i hi => package_small hA hfull hzB hband n (fun _ => hJ) (fun _ => hθ)
      (fun h => absurd h (by norm_num)) (hev i hi)
  have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), z n 3 + t * 1 ≤ 1 := by
    have hcont : Tendsto (fun t : ℝ => z n 3 + t * 1) (𝓝[>] 0) (𝓝 (z n 3)) := by
      have : Continuous fun t : ℝ => z n 3 + t * 1 := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (hcont.eventually_lt_const hθ).mono fun _ h => h.le
  obtain ⟨t, ⟨h3, h4⟩, h5, h6⟩ := ((h1.and (inside s hτ.1 hτ.2)).and (h2.and self_mem_nhdsWithin)).exists
  have h6 : (0 : ℝ) < t := h6
  refine ⟨_, h4, _, ⟨by linarith [(hzB n).2.2.2.1], h5⟩, by linarith, fun hlt => ?_, h3⟩
  have h7 : s < 0 := by
    rw [hs]; exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hJ (by linarith)) (by positivity)
  linarith [mul_neg_of_pos_of_neg h6 h7]

/-- **So one ballot on both questions is carried (PROVED)**, when such a group decides. -/
theorem package_carries [Nonempty S] (hA : AllocF W sl c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    {n : IHist S} {G : Finset I} (hG : VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G)
    (hlam : 0 < W.lam n) (hJ : 0 < room W c z n) (hθ : z n 3 < 1) (hτ : W.lo n < z n 2 ∧ z n 2 < W.hi n)
    {e v1 v2 : ℝ} (he : 0 < e) (hv : 0 < v1 + v2)
    (hside : ∀ i ∈ G, (lean W c z a n i = e ∧ v1 ≤ worth W c z a n i) ∨ (lean W c z a n i = -e ∧ v2 ≤ worth W c z a n i)) :
    ∃ τ ∈ Set.Icc (W.lo n) (W.hi n), ∃ θ ∈ Set.Icc (0 : ℝ) 1, z n 3 < θ ∧ MovesF W sl c z a n (yBoth W c z a n τ θ) := by
  obtain ⟨τ, h1, θ, h2, h3, -, h4⟩ := package_gains hA hfull hzB hband hlam hJ hθ hτ he hv hside
  exact ⟨τ, h1, θ, h2, h3, G, hG, h4⟩

/-- **And only there (PROVED).** Every group that decides has two members of opposite sides, for whom one more unit put into compute is worth no more than it costs to the two
together. Then no ballot on both questions with more compute is carried. If it is worth no less, none with less compute is. -/
theorem no_package [Nonempty S] (hA : AllocF W sl c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    {n : IHist S} {τ θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hboth : ∀ G, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G → ∃ i ∈ G, ∃ j ∈ G,
      lean W c z a n i = -lean W c z a n j ∧ (θ - z n 3) * (worth W c z a n i + worth W c z a n j) ≤ 0) : ¬ MovesF W sl c z a n (yBoth W c z a n τ θ) := by
  rintro ⟨G, hG, hg⟩
  obtain ⟨i, hi, j, hj, hop, hw⟩ := hboth G hG
  have hJ : 0 ≤ topN (W.full c) plain z n - baseN (W.full c) z n := by
    rw [← topN_plain (fun n _ => hband n) (inner_full n)]; exact sub_nonneg.mpr (base_le_top hfull hzB n)
  have key : ∀ q ∈ G, 0 < (τ - z n 2) * (W.lam n * yN (W.full c) plain z n * lean W c z a n q)
      + (θ - z n 3) * ((topN (W.full c) plain z n - baseN (W.full c) z n) * worth W c z a n q) := fun q hq => by
    have hm := mu_pos' hA hfull q n
    have h1 := both_line hA hfull hl hm0 hmK hzB hband n (τ := τ) hθ q (hg q hq)
    have e1 : dSplit (W.full c) plain z a n q = mu (W.full c) plain z a q n * lean W c z a n q := rfl
    have e2 : W.dInv c plain z a n q = mu (W.full c) plain z a q n * worth W c z a n q := by
      unfold worth; rw [mul_div_cancel₀ _ hm.ne']
    rw [e1, e2] at h1
    refine pos_of_mul_pos_right (a := mu (W.full c) plain z a q n) (h1.trans_le (le_of_eq ?_)) hm.le
    ring
  have h1 := key i hi
  have h2 := key j hj
  rw [hop] at h1
  have h3 := mul_nonpos_of_nonneg_of_nonpos hJ hw
  linarith

end TwoSides


/-- With no loans the conditions on limits hold. -/
theorem no_loans {S : Type u} [Fintype S] {W : VInf S I κ J} {lbar M ch m0 c : ℝ} (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) :
    LoanOK (W.full c) lbar M m0 4 (fun _ => m0) (fun _ _ => 0) where
  nonneg := fun _ _ => le_rfl
  carry := fun j n => by
    have e : bef (W.full c).tr (fun (_ : I) (_ : IHist S) => (0 : ℝ)) j n = 0 := by
      unfold bef; rcases (W.full c).tr.par n with _ | i <;> rfl
    rw [e, mul_zero, mul_zero]
    exact mul_nonneg (lab_nonneg hfull j n) (mul_pos (sub_pos.2 hfull.wage_ok) (hfull.mreg.Y_pos (cFl_pos hfull n) (kFl_pos hfull n))).le

/-! ## The same words for the core without loans -/

section Core

/-- With no loans a gain is a gain of the core. -/
theorem gains_core (j : I) (n : IHist S) (y' : I → IHist S → ℝ) :
    GainsF W (fun _ _ => 0) c z a j n y' ↔ W.Gains c z a j n y' := by
  unfold GainsF VInf.Gains; simp only [add_zero]

/-- And what is carried is what the core carries. -/
theorem moves_core (hK : ∀ n, 0 < kN (W.full c) plain z n) (hP : 0 < W.P.K0) (hx : ∀ j, 0 ≤ W.x0 j) (ha : ∀ j n, 0 ≤ a j n) (n : IHist S)
    (y' : I → IHist S → ℝ) : MovesF W (fun _ _ => 0) c z a n y' ↔ W.Moves c z a n y' := by
  have hv : vw (W.full c) plain z a = xN (W.full c) plain z a := by
    funext n j
    refine max_eq_right (div_nonneg ?_ (hK n).le)
    unfold ain
    rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | m
    · exact mul_nonneg (hx j) hP.le
    · exact ha j m
  unfold MovesF VInf.Moves
  rw [hv]; simp only [gains_core]

variable {lbar M ch m0 : ℝ}

omit [Fintype S] in
theorem cap_pos' (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S) :
    0 < kN (W.full c) plain z n := by
  unfold kN
  rcases (W.full c).tr.par n with _ | p
  · exact hfull.reg.K0_pos
  · exact (hfull.ψ_pos p).trans_le (hband p).1

/-- **Every vote equilibrium of the core survives one ballot on both questions wherever a group that decides agrees (PROVED).** One household that decides alone is such a group (`agrees_one`). -/
theorem core_survives [Nonempty S] (h : W.VoteEq c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) {n : IHist S} {D : Finset I}
    (hD : VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota D)
    (hag : Agrees W c z a n D) {τ θ : ℝ} (hτ : τ ∈ Set.Icc (W.lo n) (W.hi n)) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ¬ W.Moves c z a n (yBoth W c z a n τ θ) := by
  have hK := cap_pos' hfull hband
  have hP : 0 < W.P.K0 := hfull.reg.K0_pos
  have hx : ∀ j, 0 ≤ W.x0 j := hfull.x0_nonneg
  have ha : ∀ j n, 0 ≤ a j n := fun j n => (h.limits j n).1
  have hF := (zero_is_core_inf hP hx hK).2 h
  rw [← moves_core hK hP hx ha]
  refine agree_survives hF.toAllocF (slopes_of_votes hF hfull hzB hband) hfull (no_loans hfull) hm0 hmK hzB hband ?_ hag hτ hθ
  convert hD using 2
  funext j
  refine max_eq_right (div_nonneg ?_ (hK n).le)
  unfold ain
  rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | m
  · exact mul_nonneg (hx j) hP.le
  · exact ha j m

/-- **Households in proportion agree on both questions at every node (PROVED).** So in every vote equilibrium of theirs no joint change is carried. -/
theorem alike_survive [Nonempty S] [Nonempty I] [W.Plain] {k : ℕ} (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hA : CompleteLoopOneOutcome.InProportion W.toVData) (h : W.VoteEq c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S)
    {τ θ : ℝ} (hτ : τ ∈ Set.Icc (W.lo n) (W.hi n)) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : ¬ W.Moves c z a n (yBoth W c z a n τ θ) := by
  have hK := cap_pos' hfull hband
  have hs := CompleteLoopOneOutcome.alike_share b ho hA h
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf S I κ J := { D with lam := lam, kap := kap, pr := pr }
  have hℓ : ∀ j, 0 < W.ℓ j := fun j => (b.able j).elim id fun h => by rwa [hA.own j] at h
  have hx : ∀ m j, xN (W.full c) plain z a m j = W.ℓ j := fun m j => by
    show ain (W.house c) j (a j) m / _ = _
    rw [hs m j, mul_div_cancel_right₀ _ (hK m).ne']
  obtain ⟨v⟩ := ‹Nonempty S›
  have hz : ∀ m j, a j m = W.ℓ j * z m 0 := fun m j => by
    have h1 := hs (ich m v) j
    rwa [show ain (W.house c) j (a j) (ich m v) = a j m from CompleteLoopLongShareRisk.ain_par (show (itree S).par (ich m v) = some m from ipar_ich m v) _,
      show kN (W.full c) plain z (ich m v) = z m 0 from CoreForgetsStart.kN_ich _ _ _ _ _] at h1
  set C : IHist S → ℝ := fun m => W.r c z m * kN (W.full c) plain z m + wgN (W.full c) plain z m - z m 0
  have hC : ∀ m j, cN (W.house c) (W.r c z) (W.y c z) j (a j) m = W.ℓ j * C m := fun m j => by
    unfold cN; rw [hs m j, hz m j]
    show _ + W.ℓ j * wgN (W.full c) plain z m - _ = _
    simp only [C]; ring
  have hCp : ∀ m, 0 < C m := fun m => by
    obtain ⟨j⟩ := ‹Nonempty I›
    have := h.pos j m; rw [hC] at this; exact pos_of_mul_pos_right this (hℓ j).le
  obtain ⟨j0⟩ := ‹Nonempty I›
  set β := W.P.β j0
  set σ := W.σ j0
  have hmu : ∀ m j, mu (W.full c) plain z a j m = W.ℓ j ^ (-σ) * (β ^ m.1 * W.pr m * C m ^ (-σ)) := fun m j => by
    show W.P.β j ^ m.1 * W.pr m * cN (W.house c) (W.r c z) (W.y c z) j (a j) m ^ (-W.σ j) = _
    rw [hC, hA.β j j0, hA.σ j j0, Real.mul_rpow (hℓ j).le (hCp m).le]; ring
  set N : IHist S → ℝ := fun m => ((W.prod.α - z m 2 * W.lam m) * mpc (W.full c) plain z m + (W.prod.γ * mpc (W.full c) plain z m - W.prod.uc))
    + (W.prod.ω - (1 - z m 2) * W.lam m) * mpc (W.full c) plain z m
  have hN : ∀ m j, mInc (W.full c) plain z a m j = W.ℓ j * N m := fun m j => by
    unfold mInc; rw [hx]
    simp only [N]; exact (mul_add _ _ _).symm
  set Q := -(β ^ n.1 * W.pr n * C n ^ (-σ)) + ∑ s, β ^ (ich n s).1 * W.pr (ich n s) * C (ich n s) ^ (-σ) * N (ich n s) / W.bc
  have hd : ∀ j, W.dInv c plain z a n j = W.ℓ j ^ (-σ) * W.ℓ j * Q := fun j => by
    unfold VInf.dInv; simp only [hmu, hN, hx, Q]
    rw [mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun s _ => by ring
  have hp : ∀ j, 0 < W.ℓ j ^ (-σ) * W.ℓ j := fun j => mul_pos (Real.rpow_pos_of_pos (hℓ j) _) (hℓ j)
  have hD : VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota univ ∨
      ∀ G, ¬ VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G := by
    by_cases hh : ∃ G, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota G
    · obtain ⟨G, hG⟩ := hh
      exact Or.inl (lt_of_lt_of_le hG (sum_le_sum_of_subset_of_nonneg (subset_univ G) fun i _ _ =>
        (W.rl n).weights_nonneg _ (fun j => by rw [hx]; exact (hℓ j).le) i))
    · exact Or.inr fun G hG => hh ⟨G, hG⟩
  rcases hD with hD | hD
  · refine core_survives h hfull hm0 hmK hzB hband hD ⟨Or.inr (Or.inr fun j _ => ?_), ?_⟩ hτ hθ
    · show _ * (W.ℓ j - xN (W.full c) plain z a n j) = 0
      rw [hx, sub_self, mul_zero]
    · rcases lt_trichotomy Q 0 with hQ | hQ | hQ
      · exact Or.inr (Or.inl fun j _ => by rw [hd]; exact mul_neg_of_pos_of_neg (hp j) hQ)
      · exact Or.inr (Or.inr fun j _ => by rw [hd, hQ, mul_zero])
      · exact Or.inl fun j _ => by rw [hd]; exact mul_pos (hp j) hQ
  · rintro ⟨G, hG, -⟩; exact hD G hG

/-- **Where there is no levy a joint ballot is a ballot on investment (PROVED)**, so nothing new can be carried there. -/
theorem no_levy_survives (h : W.VoteEq c z a) {n : IHist S} (h0 : W.lam n = 0) {τ θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ¬ W.Moves c z a n (yBoth W c z a n τ θ) := by
  have e : yBoth W c z a n τ θ = yInv (W.full c) plain z a n θ := by
    funext j k; unfold yBoth ySplit VInf.y
    rw [show (W.full c).lam n = 0 from h0]; simp
  rw [e]; exact h.invest_unbeaten n θ hθ

end Core

/-! ## A plan that stays the same at every date -/

section Steady

open EndogenousLoopClosure CompleteLoopRationed CompleteLoopLongShare CompleteLoopLongShareWorkers

variable {W : VInf Unit I κ J} {lbar c : ℝ} {k : ℕ}

/-- Capital `K`, compute `C`, the split `τ` and the share of investment `θ` at every date. -/
def same (K C τ θ : ℝ) : Plan (IHist Unit) := fun _ => ![K, C, τ, θ]

/-- **When a plan that never changes is an outcome of best plans (PROVED).** A certain future with financing open and a steady levy. Compute is short, and the share `θ` of the
rent, or of what is useful, just makes good what wears out. The return is worth everybody's patience. Then everybody keeps the claims of the start for ever. This is
`CompleteLoopLongShareWorkers.any_division_lasts` without its condition that compute doesn't wear out. -/
theorem steady [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1) {l τ θ : ℝ} (hlam : ∀ n, W.lam n = l)
    (htop : W.topUp = 0) (hτ : τ ∈ Set.Icc W.tlo W.thi) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hc : c ≤ (1 - W.dc) * capTot W.P)
    (hCD : capTot W.P ≤ W.prod.D W.P.K0)
    (hinv : θ * min (W.prod.rn (capTot W.P) W.P.K0) (W.bc * (W.prod.D W.P.K0 - (1 - W.dc) * capTot W.P)) = W.bc * (W.dc * capTot W.P))
    (hβ : ∀ j, W.P.β j * (((W.prod.α - τ * l) * W.prod.Y (capTot W.P) W.P.K0 + (W.prod.rn (capTot W.P) W.P.K0 - W.bc * (W.dc * capTot W.P))) / W.P.K0
      + (1 - W.P.δ)) = 1) :
    AllocF W (fun _ _ => 0) c (same W.P.K0 (capTot W.P) τ θ) (fun j _ => W.x0 j * W.P.K0) ∧
      (∀ n, kN (W.full c) plain (same W.P.K0 (capTot W.P) τ θ) n = W.P.K0) ∧
      (∀ n, CompleteLoopVoteTree.cap (W.full c) (same W.P.K0 (capTot W.P) τ θ) n = capTot W.P) ∧
      (∀ n, topN (W.full c) plain (same W.P.K0 (capTot W.P) τ θ) n
        = min (W.prod.rn (capTot W.P) W.P.K0) (W.bc * (W.prod.D W.P.K0 - (1 - W.dc) * capTot W.P)) ∧ baseN (W.full c) (same W.P.K0 (capTot W.P) τ θ) n = 0) ∧
      (∀ n j, xN (W.full c) plain (same W.P.K0 (capTot W.P) τ θ) (fun j _ => W.x0 j * W.P.K0) n j = W.x0 j) ∧
      ∀ j n m, cN (W.house c) (W.r c (same W.P.K0 (capTot W.P) τ θ)) (W.y c (same W.P.K0 (capTot W.P) τ θ)) j (fun _ => W.x0 j * W.P.K0) n
        = cN (W.house c) (W.r c (same W.P.K0 (capTot W.P) τ θ)) (W.y c (same W.P.K0 (capTot W.P) τ θ)) j (fun _ => W.x0 j * W.P.K0) m := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf Unit I κ J := { D with lam := lam, kap := kap, pr := pr }
  set K := W.P.K0 with hKd
  set C := capTot W.P with hCd
  set z := same K C τ θ with hz
  set a : I → IHist Unit → ℝ := fun j _ => W.x0 j * K with ha
  set I0 := W.bc * (W.dc * C) with hI0
  have hK : 0 < K := b.reg.K0_pos
  have hC : 0 < C := capTot_pos b.reg
  have hdc := b.dc_nonneg
  have eK : ∀ n, kN (W.full c) plain z n = K := fun n => by
    unfold kN; rcases (W.full c).tr.par n with _ | m <;> rfl
  have eC : ∀ n, CompleteLoopVoteTree.cap (W.full c) z n = C := fun n => by
    unfold CompleteLoopVoteTree.cap; rcases (W.full c).tr.par n with _ | m <;> rfl
  have ern : ∀ n, rnN (W.full c) plain z n = W.prod.rn C K := fun n => by unfold rnN; rw [eK, eC]; rfl
  have ebase : ∀ n, baseN (W.full c) z n = 0 := fun n => by
    unfold baseN
    rw [eC, max_eq_left (show (W.full c).cl n - (1 - (W.full c).dc) * C ≤ 0 by
      show c - (1 - W.dc) * C ≤ 0; linarith), mul_zero]
  have etop : ∀ n, topN (W.full c) plain z n = min (W.prod.rn C K) (W.bc * (W.prod.D K - (1 - W.dc) * C)) := fun n => by
    unfold topN
    rw [ern, eC, topUpN_zero _ _ _ (show (W.full c).topUp = 0 from htop), add_zero, max_eq_right (show 0 ≤ (W.full c).prod.D (plain n (z n 0)) - (1 - (W.full c).dc) * C by
      show 0 ≤ W.prod.D K - (1 - W.dc) * C
      have := mul_nonneg hdc hC.le
      linarith)]
    rfl
  have ei : ∀ n, iN (W.full c) plain z n = I0 := fun n => by
    unfold iN; rw [sp_eq]; unfold room; rw [ebase, etop, sub_zero, zero_add]; exact hinv
  set R := ((W.prod.α - τ * l) * W.prod.Y C K + (W.prod.rn C K - I0)) / K + (1 - W.P.δ) with hR
  have er : ∀ n, W.r c z n = R := fun n => by
    show capI (W.full c) plain z n / kN (W.full c) plain z n = R
    unfold capI yN
    rw [ern, ei, eK, eC, show (W.full c).lam n = l from hlam n]
    show ((W.prod.α - τ * l) * W.prod.Y C K + (W.prod.rn C K - I0) + (1 - W.P.δ) * K) / K = _
    rw [hR]; field_simp
  set w := (W.prod.ω - (1 - τ) * l) * W.prod.Y C K with hw
  have ey : ∀ j n, W.y c z j n = W.ℓ j * w := fun j n => by
    show W.ℓ j * wgN (W.full c) plain z n = _
    unfold wgN yN
    rw [eK, eC, show (W.full c).lam n = l from hlam n]; rfl
  have hl0 : 0 ≤ l := hlam (at' 0) ▸ ho.lam_nonneg _
  have hl1 : l ≤ lbar := hlam (at' 0) ▸ ho.lam_le _
  have hw0 : 0 < w := by
    refine mul_pos ?_ (b.mreg.Y_pos hC hK)
    have e1 : (1 - τ) * l ≤ (1 - W.tlo) * lbar :=
      mul_le_mul (by linarith [hτ.1]) hl1 hl0 (by linarith [b.tlo_le, b.thi_le_one])
    linarith [b.wage_ok]
  have hain : ∀ j n, ain (W.house c) j (a j) n = W.x0 j * K := fun j n => by
    unfold ain; rcases (W.house c).tr.par n with _ | m <;> rfl
  have hR1 : ∀ j : I, 1 < R := fun j => by
    have h1 := hβ j
    have h2 := b.β_lt_one j
    have h3 := b.reg.β_pos j
    by_contra h4
    have := mul_le_mul_of_nonneg_left (not_lt.1 h4) h3.le
    linarith
  have hcc : ∀ j n, cN (W.house c) (W.r c z) (W.y c z) j (a j) n = (R - 1) * (W.x0 j * K) + W.ℓ j * w :=
    fun j n => by unfold cN; rw [hain, er, ey]; ring
  have hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n := fun j n => by
    rw [hcc]
    have h1 := hR1 j
    have h2 := mul_nonneg (sub_pos.2 h1).le (mul_nonneg (b.x0_nonneg j) hK.le)
    have h3 := mul_nonneg (b.ℓ_nonneg j) hw0.le
    rcases b.able j with h4 | h4
    · linarith [mul_pos h4 hw0]
    · linarith [mul_pos (sub_pos.2 h1) (mul_pos h4 hK)]
  have hlim : ∀ j, Limits (W.house c) j (a j) := fun j n =>
    ⟨mul_nonneg (b.x0_nonneg j) hK.le, fun h0 => absurd ((hk n).symm.trans h0) one_ne_zero⟩
  -- no rival plan gains more than what it leaves unpaid at the end
  have hbest : ∀ j p, Limits (W.house c) j p →
      (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j p n) → ∀ ε > 0, ∀ᶠ N in atTop,
        valN (W.at c z (W.y c z)) 0 j p N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε := by
    intro j p hp hpc ε hε
    set e := (R - 1) * (W.x0 j * K) + W.ℓ j * w with he
    have he0 : 0 < e := by have := hpos j (at' 0); rwa [hcc] at this
    set u' := e ^ (-W.σ j) with hu'
    have hu0 : 0 < u' := Real.rpow_pos_of_pos he0 _
    have hσ1 := b.σ_gt_one j
    set β := W.P.β j with hβd
    have hβ0 : 0 < β := b.reg.β_pos j
    have hβ1 : β < 1 := b.β_lt_one j
    -- the sum of the changes folds up
    have hfold : ∀ N, ∑ s ∈ range (N + 1), β ^ s
        * (cN (W.house c) (W.r c z) (W.y c z) j p (at' s) - e)
        = β ^ N * (W.x0 j * K - p (at' N)) := fun N => by
      induction N with
      | zero =>
        rw [sum_range_one]
        unfold cN
        rw [ain_zero, er, ey, he]
        ring
      | succ N ih =>
        rw [sum_range_succ, ih]
        unfold cN
        rw [ain_succ, er, ey, he, pow_succ]
        have h1 : β * R = 1 := hβ j
        linear_combination (β ^ N * (p (at' N) - W.x0 j * K)) * h1
    have hgain : ∀ N, valN (W.at c z (W.y c z)) 0 j p (N + 1)
        ≤ valN (W.at c z (W.y c z)) 0 j (a j) (N + 1) + u' * (W.x0 j * K) * β ^ N := fun N => by
      rw [val_line ho hpc, val_line ho (hpos j)]
      have h1 : ∀ s ∈ range (N + 1), β ^ s
          * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j p (at' s))
          ≤ β ^ s * crraUtility (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) (at' s))
            + u' * (β ^ s * (cN (W.house c) (W.r c z) (W.y c z) j p (at' s) - e)) := fun s _ => by
        rw [hcc]
        have h2 := (crra_supergradient_general (by linarith : 0 < W.σ j) (by linarith) he0).2 _ (hpc (at' s))
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_pos hβ0 s).le
        linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib, ← mul_sum, hfold]
      have h4 := mul_nonneg (mul_nonneg hu0.le (pow_pos hβ0 N).le) (hp (at' N)).1
      linarith
    have ht : Tendsto (fun N : ℕ => u' * (W.x0 j * K) * β ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1).const_mul (u' * (W.x0 j * K))
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (ht.eventually_lt_const hε)
    filter_upwards [eventually_ge_atTop (N0 + 1)] with N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    linarith [hgain N', hN0 N' (by omega)]
  have hxn : ∀ n j, xN (W.full c) plain z a n j = W.x0 j := fun n j => by
    have e : ain (W.house c) j (a j) n = W.x0 j * K := hain j n
    show ain (W.house c) j (a j) n / _ = _
    rw [e, eK, mul_div_cancel_right₀ _ hK.ne']
  refine ⟨⟨fun j => by simpa only [add_zero] using hlim j, hpos, fun j p hp => hbest j p (by simpa only [add_zero] using hp), fun n => ?_, fun n => ?_,
    fun n => hτ, fun n => hθ⟩, eK, eC, fun n => ⟨etop n, ebase n⟩, hxn, fun j n m => by rw [hcc, hcc]⟩
  · show K = ∑ j, W.x0 j * K
    rw [← sum_mul, b.x0_sum, one_mul]
  · unfold capOut
    rw [ite_eq_left (inner_full n), ei, eC]
    show C = (1 - W.dc) * C + W.bc * (W.dc * C) / W.bc
    rw [mul_div_cancel_left₀ _ b.bc_pos.ne']; ring

/-- **The band of such a plan (PROVED)**: capital is one number and compute at most what is asked for. -/
theorem steady_hyp [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hc0 : 0 < c) (hc : c ≤ (1 - W.dc) * capTot W.P)
    (hCD : capTot W.P ≤ W.prod.D W.P.K0) (hI : W.bc * (W.dc * capTot W.P) ≤ W.prod.rn (capTot W.P) W.P.K0) :
    VHypT (W.full c) lbar W.P.K0 (W.prod.D W.P.K0) (fun _ => W.P.K0) where
  reg := b.reg
  mreg := b.mreg
  x0_nonneg := b.x0_nonneg
  x0_sum := b.x0_sum
  work_nonneg := b.work_nonneg
  work_sum := b.work_sum
  σ_gt_one := b.σ_gt_one
  ℓ_nonneg := b.ℓ_nonneg
  able := fun j => (b.able j).imp_right fun hj => ⟨hj, b.δ_lt_one⟩
  ℓ_sum := b.ℓ_sum
  δ_nonneg := b.δ_pos.le
  lam_nonneg := ho.lam_nonneg
  lam_le := ho.lam_le
  kap_open := ho.open_or
  pr_pos := ho.pr_pos
  dc_nonneg := b.dc_nonneg
  dc_lt_one := b.dc_lt_one
  bc_pos := b.bc_pos
  tlo_nonneg := b.tlo_nonneg
  tlo_le := b.tlo_le
  thi_le_one := b.thi_le_one
  cap_ok := b.cap_ok
  wage_ok := b.wage_ok
  quota := b.quota
  weights_cont := b.weights_cont
  K0_le := le_rfl
  ψ_pos := fun _ => b.reg.K0_pos
  ψ_le := fun _ => le_rfl
  le_ch := hCD
  demand_ch := le_rfl
  cl_pos := fun _ => hc0
  cl_le := fun _ => by
    have := mul_nonneg b.dc_nonneg (capTot_pos b.reg).le
    show c ≤ _; linarith
  cl_demand := fun _ => by
    have := mul_nonneg b.dc_nonneg (capTot_pos b.reg).le
    show c ≤ W.prod.D W.P.K0; linarith
  floor_rent := fun n C' K' h1 h2 h3 h4 => by
    have hC : 0 < capTot W.P := capTot_pos b.reg
    have hdC := mul_nonneg b.dc_nonneg hC.le
    have e : K' = W.P.K0 := le_antisymm h4 (by
      refine le_trans (le_of_eq ?_) h3
      unfold kFl; rcases (W.full c).tr.par n with _ | m <;> rfl)
    subst e
    have hcC : c ≤ C' := by
      refine le_trans ?_ h1
      unfold cFl; rcases (W.full c).tr.par n with _ | m
      · show c ≤ capTot W.P; linarith
      · exact le_rfl
    have hC' : 0 < C' := hc0.trans_le hcC
    show W.bc * (c - (1 - W.dc) * C') ≤ W.prod.rn C' W.P.K0
    rcases le_total c ((1 - W.dc) * C') with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos b.bc_pos.le (by linarith)).trans (b.mreg.rn_nonneg hC' b.reg.K0_pos)
    -- compute is under its first level, where a unit of it earns at least what it earns there
    have hle : C' ≤ capTot W.P := by
      by_contra hgt
      have := mul_lt_mul_of_pos_left (not_le.1 hgt) (show 0 < 1 - W.dc by linarith [b.dc_lt_one])
      linarith
    have hb := b.mreg.bs_pos b.reg.K0_pos
    rw [b.mreg.rn_eq hC b.reg.K0_pos, min_eq_right hCD, b.mreg.Y_binding hC b.reg.K0_pos hCD] at hI
    rw [b.mreg.rn_eq hC' b.reg.K0_pos, min_eq_right (hle.trans hCD), b.mreg.Y_binding hC' b.reg.K0_pos (hle.trans hCD)]
    set q := C' / capTot W.P with hq
    have hq0 : 0 < q := div_pos hC' hC
    have hq1 : q ≤ 1 := (div_le_one hC).2 hle
    have eC : C' = q * capTot W.P := (div_mul_cancel₀ _ hC.ne').symm
    have hpow : q * capTot W.P ^ W.prod.g ≤ C' ^ W.prod.g := by
      rw [eC, Real.mul_rpow hq0.le hC.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hC.le _)
      calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 b.mreg.g_lt_one.le
    have h5 := mul_le_mul_of_nonneg_left hpow (mul_pos b.mreg.γ_pos hb).le
    have h6 := mul_le_mul_of_nonneg_left hI hq0.le
    have h7 : W.bc * (c - (1 - W.dc) * C') ≤ q * (W.bc * (W.dc * capTot W.P)) := by
      have : W.bc * (c - (1 - W.dc) * C') ≤ W.bc * (W.dc * C') := mul_le_mul_of_nonneg_left (by linarith) b.bc_pos.le
      refine this.trans (le_of_eq ?_)
      rw [eC]; ring
    have h8 : W.prod.uc * C' = q * (W.prod.uc * capTot W.P) := by rw [eC]; ring
    linarith

/-- **What a unit put into compute is worth under such a plan (PROVED).** -/
theorem steady_worth [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {l τ θ : ℝ} (hlam : ∀ n, W.lam n = l)
    (hCD : capTot W.P ≤ W.prod.D W.P.K0) {z : Plan (IHist Unit)} (hz : z = same W.P.K0 (capTot W.P) τ θ) {a : I → IHist Unit → ℝ}
    (hpos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    (hsame : ∀ j n m, cN (W.house c) (W.r c z) (W.y c z) j (a j) n = cN (W.house c) (W.r c z) (W.y c z) j (a j) m)
    (hx : ∀ n j, xN (W.full c) plain z a n j = W.x0 j) (n : IHist Unit) (j : I) :
    worth W c z a n j = -W.x0 j + W.P.β j * (W.x0 j * ((W.prod.α - τ * l + W.prod.γ) * (W.prod.g * W.prod.Y (capTot W.P) W.P.K0 / capTot W.P) - W.prod.uc)
      + W.ℓ j * ((W.prod.ω - (1 - τ) * l) * (W.prod.g * W.prod.Y (capTot W.P) W.P.K0 / capTot W.P))) / W.bc := by
  obtain ⟨D, lam, kap, pr, rfl⟩ := VInf.Plain.out W
  set W : VInf Unit I κ J := { D with lam := lam, kap := kap, pr := pr }
  have hC : 0 < capTot W.P := capTot_pos b.reg
  set u := cN (W.house c) (W.r c z) (W.y c z) j (a j) n ^ (-W.σ j) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (hpos j n) _
  have e1 : ∀ m, mu (W.full c) plain z a j m = W.P.β j ^ m.1 * u := fun m => by
    unfold mu
    show W.P.β j ^ m.1 * W.pr m * cN (W.house c) (W.r c z) (W.y c z) j (a j) m ^ (-W.σ j) = _
    rw [at_eq m, chance_one ho, mul_one, hsame j (at' m.1) n]
  have hβ : 0 < W.P.β j ^ n.1 := pow_pos (b.reg.β_pos j) _
  have ek : ∀ m, kN (W.full c) plain z m = W.P.K0 := fun m => by
    rw [hz]; unfold kN; rcases (W.full c).tr.par m with _ | q <;> rfl
  have ec : ∀ m, CompleteLoopVoteTree.cap (W.full c) z m = capTot W.P := fun m => by
    rw [hz]; unfold CompleteLoopVoteTree.cap; rcases (W.full c).tr.par m with _ | q <;> rfl
  have em : ∀ m, mpc (W.full c) plain z m = W.prod.g * W.prod.Y (capTot W.P) W.P.K0 / capTot W.P := fun m => by
    unfold mpc
    rw [ek, ec, b.mreg.Y_binding hC b.reg.K0_pos hCD]
    show W.prod.g * (W.prod.bs W.P.K0 * _) = _
    have : capTot W.P ^ W.prod.g = capTot W.P ^ (W.prod.g - 1) * capTot W.P := by
      rw [← Real.rpow_add_one hC.ne', sub_add_cancel]
    rw [this]; field_simp; rfl
  have ez : ∀ m, z m 2 = τ := fun m => by rw [hz]; rfl
  unfold worth VInf.dInv
  rw [Fintype.sum_unique, hx, e1, e1]
  unfold mInc
  rw [em, hx, ez]
  show (-(W.P.β j ^ n.1 * u * W.x0 j) + W.P.β j ^ (n.1 + 1) * u * (W.x0 j * ((W.prod.α - τ * W.lam _) * _ + (W.prod.γ * _ - W.prod.uc))
    + W.ℓ j * ((W.prod.ω - (1 - τ) * W.lam _) * _)) / W.bc) / (W.P.β j ^ n.1 * u) = _
  rw [hlam, pow_succ]
  have := b.bc_pos.ne'
  field_simp
  ring

/-- **Slopes, best plans and a band make a vote equilibrium of the core (PROVED).** -/
theorem votes_from_slopes {S : Type u} [Fintype S] [Nonempty S] {W : VInf S I κ J} {lbar c m0 M ch : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hA : AllocF W (fun _ _ => 0) c z a) (hs : SlopesF W c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0) (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    VoteEqF W (fun _ _ => 0) c z a :=
  { hA with
    split_unbeaten := split_unbeatenF hA hs hfull hzB hband
    invest_unbeaten := invest_unbeatenF hA hs hfull (no_loans hfull) hm0 hmK hzB hband }

end Steady

/-! ## Yearly numbers: four people, three votes needed -/

section Witness

open DatedJointExistence EndogenousLoopClosure CompleteLoopRationed CompleteLoopVoteMarket CompleteLoopLongShare CoreTwoAnswersForever

/-- Output a year, when a unit of compute costs `b`. It is the number at which the return is worth a patience of `0.96` with capital 64 and compute `1/4`. -/
noncomputable def outB (b : ℝ) : ℝ := (584 / 75 + 1 / 5 + b / 20) / (37 / 100)

/-- The core's yearly technology: shares `0.33` for capital and `0.05` for compute, capital loses 8% a year, patience `0.96`. The level is the one that gives `outB`. -/
noncomputable def boxP (b : ℝ) : CanonicalPrimitives (Fin 4) (Fin 1) (Fin 1) :=
  { townP with
    β := fun _ => 24 / 25
    A := outB b / (64 ^ (33 / 100 : ℝ) * (1 / 4) ^ (1 / 20 : ℝ))
    q := fun _ => 4 / 5
    a := fun _ => 1 }

/-- Two alike owners who don't work, persons 0 and 1, and two alike workers without claims, persons 2 and 3. One vote each, and more than half carry a change. Compute loses a fifth a
year, and a unit of it costs `b`. The split may be anything. -/
noncomputable def boxD (b : ℝ) : VData (Fin 4) (Fin 1) (Fin 1) where
  P := boxP b
  x0 := ![1 / 2, 1 / 2, 0, 0]
  σ := fun _ => 2
  ℓ := ![0, 0, 1 / 2, 1 / 2]
  prod := fixedL (boxP b)
  work := fun _ _ _ => 0
  dc := 1 / 5
  bc := b
  tlo := 0
  thi := 1
  rule := voice none

/-- A certain future with a levy of 2% of output and financing open. -/
noncomputable def boxW (b : ℝ) : VInf Unit (Fin 4) (Fin 1) (Fin 1) :=
  { boxD b with lam := fun _ => 1 / 50, kap := fun _ => 1, pr := fun _ => 1 }

instance (b : ℝ) : (boxW b).Plain := ⟨rfl, rfl, rfl, rfl, rfl⟩

variable {b : ℝ}

theorem outB_pos (hb : 0 < b) : 0 < outB b := by unfold outB; positivity

theorem box_num : (boxP b).α = 33 / 100 ∧ (boxP b).γ = 1 / 20 ∧ (boxP b).δ = 2 / 25 ∧ (boxP b).Lbar = 1 ∧ (boxP b).K0 = 64 ∧ capTot (boxP b) = 1 / 4 :=
  townP_num.2

theorem boxP_regular (hb : 0 < b) : Regular (boxP b) :=
  { townP_regular with
    β_pos := fun _ => by show (0 : ℝ) < 24 / 25; norm_num
    A_pos := div_pos (outB_pos hb) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
    unitCost_pos := by simp [boxP, JointComputeFactorChoice.unitCost] }

theorem boxP_lt : (boxP b).α + (boxP b).γ < 1 := by rw [(box_num (b := b)).1, (box_num (b := b)).2.1]; norm_num

theorem box_uc : (fixedL (boxP b)).uc = 4 / 5 := by
  show CompleteLoopProduction.uc (boxP b) = _
  simp [CompleteLoopProduction.uc, boxP, JointComputeFactorChoice.unitCost]

theorem box_base (hb : 0 < b) : VoteBase (boxD b) (1 / 50) where
  reg := boxP_regular hb
  mreg := fixedL_reg (boxP_regular hb) boxP_lt
  top := fixedL_top (boxP_regular hb) boxP_lt
  β_lt_one := fun _ => by show (24 / 25 : ℝ) < 1; norm_num
  σ_gt_one := fun _ => by show (1 : ℝ) < 2; norm_num
  ℓ_nonneg := fun j => by fin_cases j <;> norm_num [boxD]
  ℓ_sum := by norm_num [boxD, Fin.sum_univ_four]
  δ_pos := by show 0 < (boxP b).δ; rw [(box_num (b := b)).2.2.1]; norm_num
  δ_lt_one := by show (boxP b).δ < 1; rw [(box_num (b := b)).2.2.1]; norm_num
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := by norm_num [boxD]
  thi_le_one := le_rfl
  cap_ok := by show (1 : ℝ) * (1 / 50) < (boxP b).α; rw [(box_num (b := b)).1]; norm_num
  wage_ok := by show ((1 : ℝ) - 0) * (1 / 50) < 1 - (boxP b).α - (boxP b).γ; rw [(box_num (b := b)).1, (box_num (b := b)).2.1]; norm_num
  x0_nonneg := fun j => by fin_cases j <;> norm_num [boxD]
  x0_sum := by norm_num [boxD, Fin.sum_univ_four]
  able := fun j => by fin_cases j <;> norm_num [boxD]
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 4, (0 : ℝ) = (1 - (boxP b).α - (boxP b).γ - (1 - (boxP b).α - (boxP b).γ)) * _
    simp
  dc_nonneg := by norm_num [boxD]
  dc_lt_one := by norm_num [boxD]
  bc_pos := hb
  quota := le_rfl
  weights_cont := fun _ => continuous_const

theorem box_ok : InfOK (boxW b) (1 / 50) 0 where
  lam_nonneg := fun _ => by show (0 : ℝ) ≤ 1 / 50; norm_num
  lam_le := fun _ => le_rfl
  open_or := fun _ => Or.inr rfl
  rows := fun n => by show row _ (fun _ => 1) n ≤ 0; rw [row_eq]; simp
  pr_pos := fun _ => one_pos
  pr_root := fun _ => rfl
  pr_sum := fun _ => by show ∑ _s : Unit, (1 : ℝ) = 1; simp

theorem box_bs : (fixedL (boxP b)).bs 64 * (1 / 4) ^ (fixedL (boxP b)).g = outB b := by
  show bse (boxP b) 64 * (1 / 4) ^ (boxP b).γ = _
  unfold bse FirmOptimalComputeDemand.base
  rw [(box_num (b := b)).1, (box_num (b := b)).2.1, (box_num (b := b)).2.2.2.1, Real.one_rpow, mul_one]
  show outB b / _ * _ * _ = _
  have h1 : (0 : ℝ) < 64 ^ (33 / 100 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < (1 / 4) ^ (1 / 20 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  field_simp

/-- Compute is short, and output and the rent are what they should be. -/
theorem box_out (hb : 0 < b) : (1 / 4 : ℝ) < (fixedL (boxP b)).D 64 ∧ (fixedL (boxP b)).Y (1 / 4) 64 = outB b ∧
    (fixedL (boxP b)).rn (1 / 4) 64 = 1 / 20 * outB b - 1 / 5 := by
  have H : MktReg (fixedL (boxP b)) := (box_base hb).mreg
  have h4 : (0 : ℝ) < 1 / 4 := by norm_num
  have h64 : (0 : ℝ) < 64 := by norm_num
  have hg : (fixedL (boxP b)).γ = 1 / 20 := (box_num (b := b)).2.1
  have hY : 21 < outB b := by unfold outB; rw [lt_div_iff₀ (by norm_num)]; linarith
  have hle := CoreTwoAnswers.below_demand H h4 h64 (by rw [box_bs, box_uc, hg]; linarith)
  have e1 : (fixedL (boxP b)).Y (1 / 4) 64 = outB b := by rw [H.Y_binding h4 h64 hle, box_bs]
  have e2 : (fixedL (boxP b)).rn (1 / 4) 64 = 1 / 20 * outB b - 1 / 5 := by
    rw [H.rn_eq h4 h64, min_eq_right hle, e1, box_uc, hg]; norm_num
  exact ⟨(H.rn_pos_iff h4 h64).1 (by rw [e2]; linarith), e1, e2⟩

/-- The most that is useful to invest at the constant plan. -/
noncomputable def topB (b : ℝ) : ℝ := min ((fixedL (boxP b)).rn (1 / 4) 64) (b * ((fixedL (boxP b)).D 64 - (1 - 1 / 5) * (1 / 4)))

theorem topB_big (hb : 0 < b) (h3 : b ≤ 4) : b / 20 < topB b := by
  obtain ⟨h1, -, h2⟩ := box_out hb
  refine lt_min ?_ ?_
  · rw [h2]
    have : 21 < outB b := by unfold outB; rw [lt_div_iff₀ (by norm_num)]; linarith
    linarith
  · have := mul_lt_mul_of_pos_left h1 hb; linarith

/-- Capital 64, compute `1/4`, the levy split half and half, and the investment that makes good the wear. -/
noncomputable def boxZ (b : ℝ) : Plan (IHist Unit) := same 64 (1 / 4) (1 / 2) (b / 20 / topB b)

/-- The two owners keep half of all claims each. -/
noncomputable def boxA (b : ℝ) : Fin 4 → IHist Unit → ℝ := fun j _ => (boxD b).x0 j * 64

/-- **The constant plan (PROVED)**: best plans, its band, and what a unit put into compute is worth to each side. -/
theorem box_facts (hb : 0 < b) (h3 : b ≤ 4) :
    AllocF (boxW b) (fun _ _ => 0) (1 / 10) (boxZ b) (boxA b) ∧
    VHypT ((boxW b).full (1 / 10)) (1 / 50) 64 ((fixedL (boxP b)).D 64) (fun _ => 64) ∧
    boxZ b ∈ ZBox ((boxW b).full (1 / 10)) 64 ((fixedL (boxP b)).D 64) ∧
    (∀ n, room (boxW b) (1 / 10) (boxZ b) n = topB b) ∧
    (∀ n j, lean (boxW b) (1 / 10) (boxZ b) (boxA b) n j = (boxD b).ℓ j - (boxD b).x0 j) ∧
    ∀ n j, worth (boxW b) (1 / 10) (boxZ b) (boxA b) n j = -(boxD b).x0 j
      + 24 / 25 * ((boxD b).x0 j * (37 / 100 * (outB b / 5) - 4 / 5) + (boxD b).ℓ j * (61 / 100 * (outB b / 5))) / b := by
  have B : VoteBase (boxW b).toVData (1 / 50) := box_base hb
  have ho := box_ok (b := b)
  obtain ⟨h1, h2, hrn⟩ := box_out hb
  have hT := topB_big hb h3
  have hT0 : 0 < topB b := (by positivity : (0 : ℝ) < b / 20).trans hT
  have eK : (boxW b).P.K0 = 64 := (box_num (b := b)).2.2.2.2.1
  have eC : capTot (boxW b).P = 1 / 4 := (box_num (b := b)).2.2.2.2.2
  have eα : (boxW b).prod.α = 33 / 100 := (box_num (b := b)).1
  have eγ : (boxW b).prod.γ = 1 / 20 := (box_num (b := b)).2.1
  have eg : (boxW b).prod.g = 1 / 20 := (box_num (b := b)).2.1
  have eω : (boxW b).prod.ω = 62 / 100 := by show 1 - (boxP b).α - (boxP b).γ = _; rw [(box_num (b := b)).1, (box_num (b := b)).2.1]; norm_num
  have eδ : (boxW b).P.δ = 2 / 25 := (box_num (b := b)).2.2.1
  have hI : (boxW b).bc * ((boxW b).dc * capTot (boxW b).P) = b / 20 := by rw [eC]; show b * (1 / 5 * (1 / 4)) = _; ring
  have hθ : b / 20 / topB b ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hT0).2 hT.le⟩
  have st := steady (W := boxW b) (c := 1 / 10) B ho (fun _ => rfl) (l := 1 / 50) (τ := 1 / 2) (θ := b / 20 / topB b) (fun _ => rfl) rfl
    ⟨by show (0 : ℝ) ≤ 1 / 2; norm_num, by show (1 / 2 : ℝ) ≤ 1; norm_num⟩ hθ
    (by rw [eC]; show (1 / 10 : ℝ) ≤ (1 - 1 / 5) * (1 / 4); norm_num) (by rw [eC, eK]; exact h1.le)
    (by rw [hI, eC, eK]; exact div_mul_cancel₀ _ hT0.ne')
    (fun j => by
      rw [hI, eC, eK, eα, eδ, show (boxW b).prod.Y (1 / 4) 64 = outB b from h2, show (boxW b).prod.rn (1 / 4) 64 = _ from hrn]
      show (24 / 25 : ℝ) * _ = 1
      unfold outB; ring)
  rw [eC, eK] at st
  obtain ⟨hA, hK, hC, htop, hx, hcc⟩ := st
  have hy := steady_hyp (W := boxW b) (c := 1 / 10) B ho (by norm_num) (by rw [eC]; show (1 / 10 : ℝ) ≤ (1 - 1 / 5) * (1 / 4); norm_num)
    (by rw [eC, eK]; exact h1.le) (by rw [hI, eC, eK, show (boxW b).prod.rn (1 / 4) 64 = _ from hrn]
                                      have : 21 < outB b := by unfold outB; rw [lt_div_iff₀ (by norm_num)]; linarith
                                      linarith)
  rw [eK] at hy
  refine ⟨hA, hy, fun n => ⟨⟨by show (0 : ℝ) ≤ 64; norm_num, by show (64 : ℝ) ≤ 64; exact le_rfl⟩,
    ⟨by show (1 / 10 : ℝ) ≤ 1 / 4; norm_num, h1.le⟩, ⟨by show (0 : ℝ) ≤ 1 / 2; norm_num, by show (1 / 2 : ℝ) ≤ 1; norm_num⟩, hθ⟩,
    fun n => ?_, fun n j => ?_, fun n j => ?_⟩
  · have := htop n
    unfold room
    show topN _ _ (same 64 (1 / 4) (1 / 2) (b / 20 / topB b)) n - baseN _ (same 64 (1 / 4) (1 / 2) (b / 20 / topB b)) n = _
    rw [this.1, this.2, sub_zero]; rfl
  · show (boxD b).ℓ j - xN _ _ (same 64 (1 / 4) (1 / 2) (b / 20 / topB b)) _ n j = _
    exact congrArg _ (hx n j)
  · have e := steady_worth (W := boxW b) (c := 1 / 10) B ho (l := 1 / 50) (τ := 1 / 2) (θ := b / 20 / topB b) (fun _ => rfl)
      (by rw [eC, eK]; exact h1.le) (z := boxZ b) (by rw [eK, eC]; rfl) (a := boxA b) hA.pos hcc hx n j
    rw [e, eC, eK, eα, eγ, eg, eω, show (boxW b).prod.Y (1 / 4) 64 = outB b from h2, show (boxW b).prod.uc = 4 / 5 from box_uc]
    show -(boxD b).x0 j + 24 / 25 * ((boxD b).x0 j * _ + (boxD b).ℓ j * _) / b = _
    congr 3
    ring

/-- More than half of four votes: such a group has an owner and a worker in it. -/
theorem box_groups {y : Fin 4 → ℝ} {G : Finset (Fin 4)} (hG : VotingPower.Decisive ((voice none).weights y) (voice none).quota G) :
    (0 ∈ G ∨ 1 ∈ G) ∧ (2 ∈ G ∨ 3 ∈ G) := by
  have h1 : 2 < G.card := by
    unfold VotingPower.Decisive VotingPower.weight at hG
    have h2 : (1 / 2 : ℝ) * ∑ _i : Fin 4, (1 : ℝ) < ∑ _i ∈ G, (1 : ℝ) := hG
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h2
    have : (2 : ℝ) < G.card := by linarith
    exact_mod_cast this
  clear hG
  revert G; decide

/-- A side's worth of one more unit, twice over: owners. -/
noncomputable def ownB (b : ℝ) : ℝ := -(1 / 2) + 24 / 25 * (1 / 2 * (37 / 100 * (outB b / 5) - 4 / 5)) / b
/-- And workers. -/
noncomputable def workB (b : ℝ) : ℝ := 24 / 25 * (1 / 2 * (61 / 100 * (outB b / 5))) / b

theorem box_sides (hb : 0 < b) (h3 : b ≤ 4) (n : IHist Unit) :
    (∀ i : Fin 4, i = 0 ∨ i = 1 → lean (boxW b) (1 / 10) (boxZ b) (boxA b) n i = -(1 / 2) ∧ worth (boxW b) (1 / 10) (boxZ b) (boxA b) n i = ownB b) ∧
    ∀ i : Fin 4, i = 2 ∨ i = 3 → lean (boxW b) (1 / 10) (boxZ b) (boxA b) n i = 1 / 2 ∧ worth (boxW b) (1 / 10) (boxZ b) (boxA b) n i = workB b := by
  obtain ⟨-, -, -, -, h1, h2⟩ := box_facts hb h3
  constructor
  all_goals
    rintro i (rfl | rfl) <;> rw [h1, h2] <;> constructor <;> simp [boxD, ownB, workB]

/-- **With one ballot for each question the plan is an outcome of the core (PROVED)**, for every cost of compute from `4/5` to `4`: owners want no more compute and workers want more, and
neither side has three votes. -/
theorem box_votes (hb : 4 / 5 ≤ b) (h3 : b ≤ 4) : VoteEqF (boxW b) (fun _ _ => 0) (1 / 10) (boxZ b) (boxA b) ∧ (boxW b).VoteEq (1 / 10) (boxZ b) (boxA b) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hA, hy, hz, hr, -, -⟩ := box_facts hb0 h3
  have hm := fun j n => mu_pos' hA hy j n
  have hown : ownB b ≤ 0 := by
    unfold ownB outB
    rw [neg_add_nonpos_iff, div_le_iff₀ hb0]; linarith
  have hwork : 0 < workB b := by have := outB_pos hb0; unfold workB; positivity
  have ds : ∀ n i, dSplit ((boxW b).full (1 / 10)) plain (boxZ b) (boxA b) n i
      = mu ((boxW b).full (1 / 10)) plain (boxZ b) (boxA b) i n * lean (boxW b) (1 / 10) (boxZ b) (boxA b) n i := fun _ _ => rfl
  have di : ∀ n i, (boxW b).dInv (1 / 10) plain (boxZ b) (boxA b) n i
      = mu ((boxW b).full (1 / 10)) plain (boxZ b) (boxA b) i n * worth (boxW b) (1 / 10) (boxZ b) (boxA b) n i := fun n i => by
    unfold worth; rw [mul_div_cancel₀ _ (hm i n).ne']
  have own : ∀ G : Finset (Fin 4), (0 ∈ G ∨ 1 ∈ G) → ∃ i ∈ G, i = 0 ∨ i = 1 := fun G h => h.elim (fun h => ⟨0, h, Or.inl rfl⟩) fun h => ⟨1, h, Or.inr rfl⟩
  have wrk : ∀ G : Finset (Fin 4), (2 ∈ G ∨ 3 ∈ G) → ∃ i ∈ G, i = 2 ∨ i = 3 := fun G h => h.elim (fun h => ⟨2, h, Or.inl rfl⟩) fun h => ⟨3, h, Or.inr rfl⟩
  have hs : SlopesF (boxW b) (1 / 10) (boxZ b) (boxA b) := by
    constructor
    · intro n G _ hG h
      obtain ⟨i, hi, hi'⟩ := own G (box_groups hG).1
      have h1 := h i hi
      rw [ds, ((box_sides hb0 h3 n).1 i hi').1] at h1
      linarith [hm i n]
    · intro n G _ hG h
      obtain ⟨i, hi, hi'⟩ := wrk G (box_groups hG).2
      have h1 := h i hi
      rw [ds, ((box_sides hb0 h3 n).2 i hi').1] at h1
      linarith [hm i n]
    · intro n G _ hG h
      obtain ⟨i, hi, hi'⟩ := own G (box_groups hG).1
      have h1 := h i hi
      rw [di, ((box_sides hb0 h3 n).1 i hi').2] at h1
      exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hm i n).le hown))
    · intro n G _ hG h
      obtain ⟨i, hi, hi'⟩ := wrk G (box_groups hG).2
      have h1 := h i hi
      rw [di, ((box_sides hb0 h3 n).2 i hi').2] at h1
      exact absurd h1 (not_lt.2 (mul_pos (hm i n) hwork).le)
  have eK : (boxW b).P.K0 = 64 := (box_num (b := b)).2.2.2.2.1
  have hv := votes_from_slopes hA hs hy (by norm_num) (by rw [eK]) hz fun _ => ⟨le_rfl, le_rfl⟩
  have B : VoteBase (boxW b).toVData (1 / 50) := box_base hb0
  exact ⟨hv, (zero_is_core_inf B.reg.K0_pos B.x0_nonneg fun n => by
    unfold kN; rcases ((boxW b).full (1 / 10)).tr.par n with _ | m
    · exact B.reg.K0_pos
    · show (0 : ℝ) < 64; norm_num).1 hv⟩

/-- **NEGATIVE: what no single ballot changes, one ballot on both questions does.** Yearly numbers with no last date. Two alike owners who don't work, two alike workers without claims, one vote each,
and three votes needed. The levy is 2% of output and split half and half. For every cost of compute from `4/5` to `3` there is an outcome of the core that never changes. At every node of it a
ballot that sets the split and the investment together is carried, with all four for it, with more compute than before, and with more of the levy on wages. -/
theorem package_NEGATIVE (hb : 4 / 5 ≤ b) (h3 : b ≤ 3) :
    (boxW b).VoteEq (1 / 10) (boxZ b) (boxA b) ∧ ∀ n, ∃ τ ∈ Set.Icc (0 : ℝ) 1, ∃ θ ∈ Set.Icc (0 : ℝ) 1, boxZ b n 3 < θ ∧ τ < 1 / 2 ∧
      (∀ i, (boxW b).Gains (1 / 10) (boxZ b) (boxA b) i n (yBoth (boxW b) (1 / 10) (boxZ b) (boxA b) n τ θ)) ∧
      (boxW b).Moves (1 / 10) (boxZ b) (boxA b) n (yBoth (boxW b) (1 / 10) (boxZ b) (boxA b) n τ θ) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨hA, hy, hz, hr, -, -⟩ := box_facts hb0 (by linarith)
  refine ⟨(box_votes hb (by linarith)).2, fun n => ?_⟩
  have hT := topB_big hb0 (by linarith : b ≤ 4)
  have hT0 : 0 < topB b := (by positivity : (0 : ℝ) < b / 20).trans hT
  have hsum : 0 < workB b + ownB b := by
    have e : workB b + ownB b = (24 / 25 * (98 / 100 * (outB b / 5) - 4 / 5) - b) / (2 * b) := by unfold workB ownB; field_simp; ring
    rw [e]; refine div_pos ?_ (by linarith)
    unfold outB; linarith
  obtain ⟨τ, h1, θ, h2, h4, h7, h5⟩ := package_gains (W := boxW b) (n := n) (G := univ) hA hy hz (fun _ => ⟨le_rfl, le_rfl⟩)
    (by show (0 : ℝ) < 1 / 50; norm_num) (by rw [hr]; exact hT0) (by show b / 20 / topB b < 1; rwa [div_lt_one hT0])
    ⟨by show (0 : ℝ) < 1 / 2; norm_num, by show (1 / 2 : ℝ) < 1; norm_num⟩ (e := 1 / 2) (by norm_num) hsum
    (fun i _ => by
      obtain ⟨o, w⟩ := box_sides hb0 (by linarith : b ≤ 4) n
      have : (i = 0 ∨ i = 1) ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
      rcases this with h | h
      · exact Or.inr ⟨(o i h).1, (o i h).2.ge⟩
      · exact Or.inl ⟨(w i h).1, (w i h).2.ge⟩)
  have h6 := fun i => (gains_core i n _).1 (h5 i (mem_univ i))
  have h8 : ownB b < workB b := by
    have h9 : ownB b ≤ 0 := by unfold ownB outB; rw [neg_add_nonpos_iff, div_le_iff₀ hb0]; linarith
    linarith
  refine ⟨τ, h1, θ, h2, h4, h7 h8, h6, univ, ?_, fun i _ => h6 i⟩
  show (1 / 2 : ℝ) * ∑ _i : Fin 4, (1 : ℝ) < ∑ _i : Fin 4, (1 : ℝ)
  norm_num

/-- The cost of compute at which one more unit is worth just what it costs to the two sides together. -/
noncomputable def evenB : ℝ := 380816 / 112685

/-- **And where compute is worth just its cost to the two sides together, the outcome survives every such ballot (PROVED).** The same economy with compute at `evenB`, about 3.38. So ballots on both
questions don't rule out outcomes. -/
theorem package_proof : (boxW evenB).VoteEq (1 / 10) (boxZ evenB) (boxA evenB) ∧
    ∀ n, ∀ τ, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ (boxW evenB).Moves (1 / 10) (boxZ evenB) (boxA evenB) n
      (yBoth (boxW evenB) (1 / 10) (boxZ evenB) (boxA evenB) n τ θ) := by
  have h0 : 4 / 5 ≤ evenB := by norm_num [evenB]
  have h3 : evenB ≤ 4 := by norm_num [evenB]
  have hb0 : 0 < evenB := by linarith
  obtain ⟨hA, hy, hz, -, -, -⟩ := box_facts hb0 h3
  refine ⟨(box_votes h0 h3).2, fun n τ θ hθ => ?_⟩
  have B : VoteBase (boxW evenB).toVData (1 / 50) := box_base hb0
  have hsum : workB evenB + ownB evenB = 0 := by unfold workB ownB outB evenB; norm_num
  rw [← moves_core (cap_pos' hy fun _ => ⟨le_rfl, le_rfl⟩) B.reg.K0_pos B.x0_nonneg fun j n => by
    simpa using (hA.limits j n).1]
  refine no_package hA hy (no_loans hy) (by norm_num) (le_of_eq (box_num (b := evenB)).2.2.2.2.1.symm) hz (fun _ => ⟨le_rfl, le_rfl⟩) hθ fun G hG => ?_
  obtain ⟨o, w⟩ := box_sides hb0 h3 n
  obtain ⟨g1, g2⟩ := box_groups hG
  have key : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 0 ∨ j = 1) → lean (boxW evenB) (1 / 10) (boxZ evenB) (boxA evenB) n i
      = -lean (boxW evenB) (1 / 10) (boxZ evenB) (boxA evenB) n j ∧ (θ - boxZ evenB n 3) * (worth (boxW evenB) (1 / 10) (boxZ evenB) (boxA evenB) n i
        + worth (boxW evenB) (1 / 10) (boxZ evenB) (boxA evenB) n j) ≤ 0 := fun i j hi hj => by
    rw [(w i hi).1, (o j hj).1, (w i hi).2, (o j hj).2, hsum, mul_zero, neg_neg]; exact ⟨rfl, le_rfl⟩
  rcases g1 with h1 | h1 <;> rcases g2 with h2 | h2
  · exact ⟨2, h2, 0, h1, key 2 0 (Or.inl rfl) (Or.inl rfl)⟩
  · exact ⟨3, h2, 0, h1, key 3 0 (Or.inr rfl) (Or.inl rfl)⟩
  · exact ⟨2, h2, 1, h1, key 2 1 (Or.inl rfl) (Or.inr rfl)⟩
  · exact ⟨3, h2, 1, h1, key 3 1 (Or.inr rfl) (Or.inr rfl)⟩

end Witness

end CoreJointBallot

#print axioms CoreJointBallot.yBoth
#print axioms CoreJointBallot.moved
#print axioms CoreJointBallot.par_ne
#print axioms CoreJointBallot.moved_now
#print axioms CoreJointBallot.moved_next
#print axioms CoreJointBallot.split_worth
#print axioms CoreJointBallot.invest_worth
#print axioms CoreJointBallot.dsum_until
#print axioms CoreJointBallot.both_line
#print axioms CoreJointBallot.OneWay
#print axioms CoreJointBallot.Agrees
#print axioms CoreJointBallot.agrees_one
#print axioms CoreJointBallot.agree_survives
#print axioms CoreJointBallot.gain_small
#print axioms CoreJointBallot.room
#print axioms CoreJointBallot.sp_eq
#print axioms CoreJointBallot.inc_deriv
#print axioms CoreJointBallot.package_small
#print axioms CoreJointBallot.both_split
#print axioms CoreJointBallot.both_inv
#print axioms CoreJointBallot.slopes_of_votes
#print axioms CoreJointBallot.worth
#print axioms CoreJointBallot.lean
#print axioms CoreJointBallot.mu_pos'
#print axioms CoreJointBallot.out_pos
#print axioms CoreJointBallot.inside
#print axioms CoreJointBallot.package_gains
#print axioms CoreJointBallot.package_carries
#print axioms CoreJointBallot.no_package
#print axioms CoreJointBallot.no_loans
#print axioms CoreJointBallot.gains_core
#print axioms CoreJointBallot.moves_core
#print axioms CoreJointBallot.cap_pos'
#print axioms CoreJointBallot.core_survives
#print axioms CoreJointBallot.alike_survive
#print axioms CoreJointBallot.no_levy_survives
#print axioms CoreJointBallot.same
#print axioms CoreJointBallot.steady
#print axioms CoreJointBallot.steady_hyp
#print axioms CoreJointBallot.steady_worth
#print axioms CoreJointBallot.votes_from_slopes
#print axioms CoreJointBallot.outB
#print axioms CoreJointBallot.boxP
#print axioms CoreJointBallot.boxD
#print axioms CoreJointBallot.boxW
#print axioms CoreJointBallot.outB_pos
#print axioms CoreJointBallot.box_num
#print axioms CoreJointBallot.boxP_regular
#print axioms CoreJointBallot.boxP_lt
#print axioms CoreJointBallot.box_uc
#print axioms CoreJointBallot.box_base
#print axioms CoreJointBallot.box_ok
#print axioms CoreJointBallot.box_bs
#print axioms CoreJointBallot.box_out
#print axioms CoreJointBallot.topB
#print axioms CoreJointBallot.topB_big
#print axioms CoreJointBallot.boxZ
#print axioms CoreJointBallot.boxA
#print axioms CoreJointBallot.box_facts
#print axioms CoreJointBallot.box_groups
#print axioms CoreJointBallot.ownB
#print axioms CoreJointBallot.workB
#print axioms CoreJointBallot.box_sides
#print axioms CoreJointBallot.box_votes
#print axioms CoreJointBallot.package_NEGATIVE
#print axioms CoreJointBallot.evenB
#print axioms CoreJointBallot.package_proof
