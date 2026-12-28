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
theorem gain_small (hA : AllocF W sl c z a) (hσ : ∀ j, 1 < W.σ j) (hπ : ∀ j n, 0 < (W.house c).π j n) {j : I} (n : IHist S)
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

end CoreJointBallot
