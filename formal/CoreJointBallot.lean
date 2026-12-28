/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreRuleKeepsItself
import CompleteLoopRiskRunsOut

/-!
WIP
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

/-- **A package is carried where new compute is worth more than it costs to the two sides together (PROVED).** In a group that decides everybody is on one of two sides.
Those on the first side gain `e` for each unit of the levy that moves to claims, and those on the second lose `e`. One more unit put into compute is worth
at least `v1` to each on the first side and `v2` to each on the second, its cost counted, and `v1 + v2` is above zero. There is a levy, new compute can still be used and is not at the most, and
the split is not at an end of the menu. Then one ballot on both questions is carried, with more compute than now. -/
theorem package_carries [Nonempty S] (hA : AllocF W sl c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    {n : IHist S} {G : Finset I} (hG : VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G)
    (hlam : 0 < W.lam n) (hJ : 0 < room W c z n) (hθ : z n 3 < 1) (hτ : W.lo n < z n 2 ∧ z n 2 < W.hi n)
    {e v1 v2 : ℝ} (he : 0 < e) (hv : 0 < v1 + v2)
    (hside : ∀ i ∈ G, (lean W c z a n i = e ∧ v1 ≤ worth W c z a n i) ∨ (lean W c z a n i = -e ∧ v2 ≤ worth W c z a n i)) :
    ∃ τ ∈ Set.Icc (W.lo n) (W.hi n), ∃ θ ∈ Set.Icc (0 : ℝ) 1, z n 3 < θ ∧ MovesF W sl c z a n (yBoth W c z a n τ θ) := by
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
  exact ⟨_, h4, _, ⟨by linarith [(hzB n).2.2.2.1], h5⟩, by linarith, G, hG, h3⟩

/-- **And only there (PROVED).** Two people of opposite sides who are both in every group that decides. If one more unit put into compute is worth no more than it costs to the two of
them together, no ballot on both questions with more compute is carried. If it is worth no less, none with less compute is. -/
theorem no_package [Nonempty S] (hA : AllocF W sl c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M)
    {n : IHist S} {i j : I} (hboth : ∀ G, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G → i ∈ G ∧ j ∈ G)
    (hop : lean W c z a n i = -lean W c z a n j) {τ θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hw : (θ - z n 3) * (worth W c z a n i + worth W c z a n j) ≤ 0) : ¬ MovesF W sl c z a n (yBoth W c z a n τ θ) := by
  rintro ⟨G, hG, hg⟩
  obtain ⟨hi, hj⟩ := hboth G hG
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

end CoreJointBallot
