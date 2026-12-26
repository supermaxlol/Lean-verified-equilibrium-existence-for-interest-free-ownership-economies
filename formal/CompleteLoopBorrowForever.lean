/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowTree
import CompleteLoopVoteTreeCut

/-!
# Loans in the core with no last date

`CompleteLoopBorrowLimit` puts a limit on loans into the core and leaves existence open. Here it is
proved for small limits. A loan is a loan of claims. Who owes `x` claims pays at the next date what
those claims bring, good or bad. No interest is fixed in advance. All claims less all debts add up to
capital.

**The theorem to cite is `small_limit_loop`.** It says that an equilibrium exists. It doesn't say
that there is only one.

## The order of the constants

1. First the data: technology, patience, labour, the bound `lbar` on the levy, and a bound `k` on how
   often financing is shut in a row. The set of shocks is not one of these data.
2. From these alone the band `m0 ≤ K ≤ M` for capital and the least capacity `cT`.
3. Then `ε > 0`, from the band. The floor for capital doesn't depend on the limits.
4. Then any finite set of shocks and its tree with no last date, any chances, any levies up to `lbar`, and any limits
   `s j n` with `0 ≤ s j n ≤ ε * (least labour of j)`. The same `ε` serves all of them.

## PROVED

- `small_limit_loop`: for each such economy there is a vote equilibrium with no last date in which
  nobody owes more than `s`. Capital stays in the band. No decisive coalition gains from another
  split of the levy or another investment at any node. Members of a coalition compare plans that may
  owe up to the limit too.
- `zero_is_core_inf`: with the limit zero, the equilibrium is `VInf.VoteEq`, the core's own.
- `loans_limit`, `slopesF_of_limit`: equilibria on trees cut at a last date
  (`CompleteLoopBorrowTree.loans_on_every_tree`) have a limit, and it is one with no last date.

## What is assumed about the limits

- `Lims.shut`: **while financing is shut, a limit wears down as capital does**, by the factor `1 - δ`
  at each shut node. This is a rule about loans, not a result. Without it the household's problem at a
  shut node is not the core's. When financing is always open it says nothing.
- `SmallF.small`: a limit is a small part of the household's labour. So who never works may not owe.
  See `CompleteLoopBorrowLimit.no_worker_on_loans_NEGATIVE` for why that is no accident.
- Limits may differ by household and by node. They are given and not voted on.

## Limits

- `ε` exists and is not computed. It depends on `k`.
- Who owes has no votes from claims. It votes with the weight zero, as in `CompleteLoopBorrowLimit`.
- Nothing is said about a debt that is not paid. Everybody can always pay here, since limits are small.
- Loans with a fixed interest are not in the model.
- For limits that are not small, existence is **OPEN**. `CompleteLoopBorrowSmall.large_limit_NEGATIVE`
  names the step that fails.
- That somebody uses a small limit is in `CompleteLoopBorrowSmall`.
-/

namespace CompleteLoopBorrowForever

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopTreeGain (incomeUp gain_bound)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree

universe u

variable {S : Type u} {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The economy -/

section Defs

variable [Fintype S] (W : VInf S I κ J) (s : I → IHist S → ℝ) (c : ℝ) (z : Plan (IHist S))
  (a : I → IHist S → ℝ)

/-- **Household `j` gains, with no last date**, among plans that owe no more than the limit.
All else is `VInf.Gains`. -/
def GainsF (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b : IHist S → ℝ, Limits (W.house c) j (fun k => b k + s j k) ∧
    (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    (∀ k, 0 < cN (W.house c) (W.r c z) y' j b k) ∧
    ∃ η > 0, ∃ᶠ N in atTop, valN (W.at c z (W.y c z)) 0 j (a j) N + η
      ≤ valN (W.at c z y') 0 j b N

/-- A decisive coalition, by the claims its members hold, whose members all gain. -/
def MovesF (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G ∧
    ∀ i ∈ G, GainsF W s c z a i n y'

/-- **The node laws and best plans with loans.** `a` counts claims, and a debt is a negative
number of claims, never below `-s`. All else is `VInf.Alloc`. -/
structure AllocF : Prop where
  limits : ∀ j, Limits (W.house c) j fun k => a j k + s j k
  pos : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n
  best : ∀ j (b : IHist S → ℝ), Limits (W.house c) j (fun k => b k + s j k) →
    (∀ n, 0 < cN (W.house c) (W.r c z) (W.y c z) j b n) → ∀ ε > 0, ∀ᶠ N in atTop,
      valN (W.at c z (W.y c z)) 0 j b N ≤ valN (W.at c z (W.y c z)) 0 j (a j) N + ε
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut (W.full c) plain z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (W.lo n) (W.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1

/-- **A vote equilibrium with loans and no last date.** -/
structure VoteEqF : Prop extends AllocF W s c z a where
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
    ¬ MovesF W s c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesF W s c z a n (yInv (W.full c) plain z a n θ)

/-- The ballots through their slopes, with the weights of claims held. Where a ballot moves
nothing, since there is no levy or no useful investment, nothing is asked. -/
structure SlopesF : Prop where
  split_up : ∀ n G, 0 < W.lam n → VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < dSplit (W.full c) plain z a n i) → z n 2 = W.hi n
  split_down : ∀ n G, 0 < W.lam n → VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, dSplit (W.full c) plain z a n i < 0) → z n 2 = W.lo n
  invest_up : ∀ n G, 0 < topN (W.full c) plain z n - baseN (W.full c) z n → VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, 0 < W.dInv c plain z a n i) → z n 3 = 1
  invest_down : ∀ n G, 0 < topN (W.full c) plain z n - baseN (W.full c) z n → VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n))
    (W.rl n).quota G → (∀ i ∈ G, W.dInv c plain z a n i < 0) → z n 3 = 0

/-- **What the limits have to meet, with no last date.** They wear down while financing is
shut, and each is at most `ε` times the household's least labour. -/
structure SmallF (ε : ℝ) : Prop where
  lims : Lims (itree S) W.kap W.P.δ s
  small : ∀ j n, s j n ≤ ε * (W.lq * W.ℓ j)

end Defs

/-- **With limit zero this is the core (PROVED).** -/
theorem zero_is_core_inf [Fintype S] {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hP : 0 < W.P.K0) (hx : ∀ j, 0 ≤ W.x0 j)
    (hk : ∀ n, 0 < kN (W.full c) plain z n) :
    VoteEqF W (fun _ _ => 0) c z a ↔ W.VoteEq c z a := by
  have hv : (∀ j n, 0 ≤ a j n) → vw (W.full c) plain z a = xN (W.full c) plain z a := fun ha => by
    funext n j
    refine max_eq_right (div_nonneg ?_ (hk n).le)
    unfold ain
    rcases (frame (W.full c) fun j => crraUtility ((W.full c).σ j)).tr.par n with _ | m
    · exact mul_nonneg (hx j) hP.le
    · exact ha j m
  have hm : (∀ j n, 0 ≤ a j n) → ∀ n y', MovesF W (fun _ _ => 0) c z a n y' ↔ W.Moves c z a n y' :=
    fun ha n y' => by
    unfold MovesF VInf.Moves GainsF VInf.Gains
    rw [hv ha]; simp only [add_zero]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
    simp only [add_zero] at h1 h3
    have ha : ∀ j n, 0 ≤ a j n := fun j n => (h1 j n).1
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, fun n τ hτ h => h8 n τ hτ ((hm ha _ _).mpr h),
      fun n τ hτ h => h9 n τ hτ ((hm ha _ _).mpr h)⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩
    have ha : ∀ j n, 0 ≤ a j n := fun j n => (h1 j n).1
    exact ⟨⟨fun j => by simpa only [add_zero] using h1 j, h2,
      fun j b hb => h3 j b (by simpa only [add_zero] using hb), h4, h5, h6, h7⟩,
      fun n τ hτ h => h8 n τ hτ ((hm ha _ _).mp h), fun n τ hτ h => h9 n τ hτ ((hm ha _ _).mp h)⟩

/-! ## The limits on a tree cut at a last date -/

section CutLims

variable [Fintype S] {W : VInf S I κ J} {s : I → IHist S → ℝ} {ε : ℝ}

/-- The limits on the cut tree. Nobody owes out of the last date. -/
noncomputable def cutS (s : I → IHist S → ℝ) (T : ℕ) (j : I) (n : Hist S T) : ℝ :=
  if n.1.val < T then s j (emb T n) else 0

omit [Fintype I] [DecidableEq I] [Fintype S] in
theorem cutS_in {T : ℕ} {j : I} {n : Hist S T} (hn : n.1.val < T) :
    cutS s T j n = s j (emb T n) := ite_eq_left hn

omit [Fintype I] [DecidableEq I] [Fintype S] in
/-- What was the limit when a node is reached is the same on the cut. -/
theorem bef_cut (T : ℕ) (j : I) (n : Hist S T) :
    bef (histTree S T) (cutS s T) j n = bef (itree S) s j (emb T n) := by
  unfold bef
  rw [show (itree S).par (emb T n) = (histPar n).map (emb T) from emb_par T n]
  rcases hp : histPar n with _ | m
  · rw [show (histTree S T).par n = none from hp]; rfl
  · rw [show (histTree S T).par n = some m from hp]
    have hr : n.1.val = m.1.val + 1 := (histTree S T).rank_par _ _ hp
    exact cutS_in (by have := n.1.isLt; omega)

omit [Fintype S] in
theorem cut_small [Nonempty S] (l : SmallF W s ε) (hε : 0 ≤ ε) (hℓ : ∀ j, 0 ≤ W.ℓ j) (T : ℕ) (c : ℝ) :
    SmallLoans (W.cut T c) ε (cutS s T) where
  lims :=
    { nonneg := fun j n => by
        unfold cutS; split_ifs
        · exact l.lims.nonneg j _
        · exact le_rfl
      shut := fun j n h0 ⟨m, hm⟩ => by
        have hr : m.1.val = n.1.val + 1 := (histTree S T).rank_par _ _ hm
        have hn : n.1.val < T := by have := m.1.isLt; omega
        rw [cutS_in hn, l.lims.shut j (emb T n) h0
          ⟨ich (emb T n) (Classical.arbitrary S), ipar_ich _ _⟩]
        exact congrArg _ (bef_cut T j n).symm }
  last := fun j n hn => by
    unfold cutS
    exact ite_eq_right fun h => hn (inner_cut h)
  small := fun j n => by
    unfold cutS; split_ifs
    · exact l.small j _
    · exact mul_nonneg hε (mul_nonneg W.keep.lq_pos.le (hℓ j))

omit [Fintype S] in
theorem cutN_emb {T : ℕ} (m : Hist S T) (h : (emb T m).1 ≤ T) : cutN T (emb T m) h = m := rfl

omit [Fintype S] in
theorem emb_cutN {T : ℕ} (n : IHist S) (h : n.1 ≤ T) : emb T (cutN T n h) = n := rfl

end CutLims

/-! ## The slopes in the limit -/

section Limit

variable [Fintype S] [DecidableEq S] [Nonempty S] {W : VInf S I κ J} {lbar m0 M cT ch : ℝ}
  {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

omit [DecidableEq S] [Nonempty S] in
/-- **Weights and slopes move continuously with plans (PROVED)**, on the whole tree. -/
theorem slopes_tend {zc : ℕ → Plan (IHist S)} {ac : ℕ → I → IHist S → ℝ}
    (hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)))
    (hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch)
    (hal : ∀ j n, Tendsto (fun q => ac q j n) atTop (𝓝 (a j n)))
    (hpos : ∀ j n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hzB : z ∈ ZBox (W.full cT) M ch)
    (hfull : VHypT (W.full cT) lbar M ch (fun _ => m0)) :
    (∀ m j, Tendsto (fun q => (W.rl m).weights
        (vw (W.full cT) (hold (fun _ => m0) M) (zc q) (ac q) m) j) atTop
      (𝓝 ((W.rl m).weights (vw (W.full cT) plain z a m) j))) ∧
    (∀ m j, Tendsto (fun q => dSplit (W.full cT) (hold (fun _ => m0) M) (zc q) (ac q) m j) atTop
      (𝓝 (dSplit (W.full cT) plain z a m j))) ∧
    (∀ m j, Tendsto (fun q => W.dInv cT (hold (fun _ => m0) M) (zc q) (ac q) m j) atTop
      (𝓝 (W.dInv cT plain z a m j))) := by
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hzct : Tendsto zc atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  -- the whole tree's quantities at the clamped plans converge
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_cont (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  have hN1 : ∀ m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).1 m) atTop
      (𝓝 ((nums (W.full cT) ρ z).1 m)) := fun m =>
    tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) m
  have hN2 : ∀ j m, Tendsto (fun q => (nums (W.full cT) ρ (zc q)).2 j m) atTop
      (𝓝 ((nums (W.full cT) ρ z).2 j m)) := fun j m =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) m
  have hkN : ∀ m, Tendsto (fun q => kN (W.full cT) ρ (zc q) m) atTop
      (𝓝 (kN (W.full cT) ρ z m)) := fun m =>
    ((continuousOn_univ.1 (kN_cont (V := W.full cT) (ψ := fun _ => m0) (M := M) m)).tendsto z).comp
      hzct
  have hcap : ∀ m, Tendsto (fun q => cap (W.full cT) (zc q) m) atTop (𝓝 (cap (W.full cT) z m)) :=
    fun m => ((continuousOn_univ.1 (cap_cont (V := W.full cT) m)).tendsto z).comp hzct
  have hain : ∀ (u : I → ℝ → ℝ) j m, Tendsto (fun q => ain (frame (W.full cT) u) j (ac q j) m)
      atTop (𝓝 (ain (frame (W.full cT) u) j (a j) m)) := by
    intro u j m
    unfold ain
    rcases (frame (W.full cT) u).tr.par m with _ | p
    · exact tendsto_const_nhds
    · exact hal j p
  have hKp : ∀ m, 0 < kN (W.full cT) ρ z m := fun m => kN_pos hfull z m
  have hCp : ∀ m, 0 < cap (W.full cT) z m := fun m => cap_pos hfull hzB m
  have hxN : ∀ m j, Tendsto (fun q => xN (W.full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (xN (W.full cT) ρ z a m j)) := fun m j =>
    (hain _ j m).div (hkN m) (hKp m).ne'
  obtain ⟨ex, emu, eds, edi⟩ := marg_hold_plain (W := W) (c := cT) (a := a) hband
  have evw : vw (W.full cT) ρ z a = vw (W.full cT) plain z a := by
    funext n j; unfold vw; rw [ex]
  have hnp := (nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z)
    fun n _ => hband n).1
  have hcN : ∀ j m, Tendsto (fun q => cN (frame (W.full cT) fun j => crraUtility (W.σ j))
      (nums (W.full cT) ρ (zc q)).1 (nums (W.full cT) ρ (zc q)).2 j (ac q j) m) atTop
      (𝓝 (cN (frame (W.full cT) fun j => crraUtility (W.σ j))
        (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m)) := fun j m =>
    (((hN1 m).mul (hain _ j m)).add (hN2 j m)).sub (hal j m)
  have hcNp : ∀ j m, 0 < cN (frame (W.full cT) fun j => crraUtility (W.σ j))
      (nums (W.full cT) ρ z).1 (nums (W.full cT) ρ z).2 j (a j) m := fun j m => by
    rw [hnp]; exact hpos j m
  have hmu : ∀ j m, Tendsto (fun q => mu (W.full cT) ρ (zc q) (ac q) j m) atTop
      (𝓝 (mu (W.full cT) ρ z a j m)) := fun j m =>
    tendsto_const_nhds.mul ((hcN j m).rpow_const (Or.inl (hcNp j m).ne'))
  have hdS : ∀ m j, Tendsto (fun q => dSplit (W.full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (dSplit (W.full cT) ρ z a m j)) := fun m j =>
    (hmu j m).mul (tendsto_const_nhds.sub (hxN m j))
  have hmpc : ∀ m, Tendsto (fun q => mpc (W.full cT) ρ (zc q) m) atTop
      (𝓝 (mpc (W.full cT) ρ z m)) := fun m =>
    tendsto_const_nhds.mul
      (((hfull.mreg.bs_cont.continuousAt (Ioi_mem_nhds (hKp m))).tendsto.comp (hkN m)).mul
        ((hcap m).rpow_const (Or.inl (hCp m).ne')))
  have hmInc : ∀ m j, Tendsto (fun q => mInc (W.full cT) ρ (zc q) (ac q) m j) atTop
      (𝓝 (mInc (W.full cT) ρ z a m j)) := fun m j =>
    ((hxN m j).mul ((((tendsto_const_nhds.sub ((hzc m 2).mul tendsto_const_nhds)).mul (hmpc m)).add
      ((tendsto_const_nhds.mul (hmpc m)).sub tendsto_const_nhds)))).add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub ((tendsto_const_nhds.sub (hzc m 2)).mul
        tendsto_const_nhds)).mul (hmpc m))))
  have hdI : ∀ m j, Tendsto (fun q => W.dInv cT ρ (zc q) (ac q) m j) atTop
      (𝓝 (W.dInv cT ρ z a m j)) := fun m j =>
    (((hmu j m).mul (hxN m j)).neg).add
      (tendsto_finsetSum _ fun s _ => ((hmu j (ich m s)).mul (hmInc (ich m s) j)).div_const _)
  have hwt : ∀ m j, Tendsto (fun q => (W.rl m).weights (vw (W.full cT) ρ (zc q) (ac q) m) j) atTop
      (𝓝 ((W.rl m).weights (vw (W.full cT) ρ z a m) j)) := fun m j =>
    ((W.keep.cont hfull.weights_cont m j).tendsto _).comp
      (tendsto_pi_nhds.2 fun j => tendsto_const_nhds.max (hxN m j))
  rw [← evw, ← eds, ← edi]
  exact ⟨hwt, hdS, hdI⟩

/-- **The slopes pass to the limit (PROVED)**, as in `CompleteLoopVoteTreeCut.slopes_of_limit`,
with votes weighed by the claims held. -/
theorem slopesF_of_limit (hφ : StrictMono φ) {zc : ℕ → Plan (IHist S)}
    (hsT : ∀ T, SlopesL (W.cut T cT) plain (zT T) (aT T))
    (hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i, zc q (emb (φ q) m) i = zT (φ q) m i)
    (hAg : ∀ q (m : Hist S (φ q)), m.1.val < φ q → Agree (zT (φ q)) (zc q) m0 M m)
    (hzc : ∀ n i, Tendsto (fun q => zc q n i) atTop (𝓝 (z n i)))
    (hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch)
    (hal : ∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop (𝓝 (a j n)))
    (hpos : ∀ j n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (hzB : z ∈ ZBox (W.full cT) M ch)
    (hfull : VHypT (W.full cT) lbar M ch (fun _ => m0)) :
    SlopesF W cT z a := by
  set ac : ℕ → I → IHist S → ℝ := fun q j => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) with hacdef
  set ρ : IHist S → ℝ → ℝ := hold (fun _ => m0) M
  have hev : ∀ (n : IHist S) (d : ℕ), ∀ᶠ q in atTop, n.1 + d < φ q := fun n d =>
    eventually_atTop.2 ⟨n.1 + d + 1, fun q hq => lt_of_lt_of_le (show n.1 + d < q by omega)
      (hφ.id_le q)⟩
  obtain ⟨hwt, hdS, hdI⟩ := slopes_tend (ac := ac) hzc hzcB hal hpos hband hzB hfull
  -- the slopes on the cuts, read on the whole tree
  have hcut : ∀ (n : IHist S) q (hq : n.1 < φ q),
      vw (W.full cT) ρ (zc q) (ac q) n = vw (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q))
        (cutN (φ q) n hq.le) ∧
      dSplit (W.full cT) ρ (zc q) (ac q) n
        = dSplit (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n hq.le) := by
    intro n q hq
    exact ⟨funext fun j => congrArg (max 0) (xN_loc (hAg q (cutN (φ q) n hq.le) hq) j),
      funext fun j => dSplit_loc (hAg q (cutN (φ q) n hq.le) hq) hq j⟩
  have hcutI : ∀ (n : IHist S) q (hq : n.1 + 1 < φ q),
      W.dInv cT ρ (zc q) (ac q) n
        = dInv (W.cut (φ q) cT) plain (zT (φ q)) (aT (φ q)) (cutN (φ q) n (by omega)) := by
    intro n q hq
    exact funext fun j => dInv_loc (n := cutN (φ q) n (by omega)) hq
      (hAg q (cutN (φ q) n (by omega)) (by show n.1 < φ q; omega))
      (fun s => hAg q (CompleteLoopRepairRisk.child (cutN (φ q) n (by omega)) (by
        show n.1 < φ q; omega) s) (by show n.1 + 1 < φ q; exact hq)) j
  refine ⟨fun n G _ hG hp => ?_, fun n G _ hG hp => ?_, fun n G _ hG hp => ?_, fun n G _ hG hp => ?_⟩
  · refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hsT (φ q)).split_up _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · refine lim_of_ev (hzc n 2) ?_
    filter_upwards [hev n 0, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdS n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, e2⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 2) ?_
    rw [e1] at hd
    exact (hsT (φ q)).split_down _ G hd fun i hi => by rw [← e2]; exact hgain i hi
  · refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (lt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hsT (φ q)).invest_up _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi
  · refine lim_of_ev (hzc n 3) ?_
    filter_upwards [hev n 1, decisive_ev (hwt n) hG, (eventually_all_finset G).2 fun i hi =>
      (hdI n i).eventually (gt_mem_nhds (hp i hi))] with q hq hd hgain
    have hq' : n.1 < φ q := by omega
    obtain ⟨e1, -⟩ := hcut n q hq'
    refine Eq.trans (hhere q (cutN (φ q) n hq'.le) hq' 3) ?_
    rw [e1] at hd
    exact (hsT (φ q)).invest_down _ G hd fun i hi => by
      rw [← hcutI n q hq]; exact hgain i hi


/-! ## The limit of equilibria on the cuts -/

/-- **An equilibrium with loans and no last date, up to the ballots' slopes (PROVED).** -/
theorem loans_limit [Nonempty I] {lbar ε R wl : ℝ} {k : ℕ} {s : I → IHist S → ℝ}
    (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hj : ∀ j, 0 < W.ℓ j ∨ W.P.β j * (1 - W.P.δ) ^ (1 - W.σ j) < 1) (hm0 : 0 < m0)
    (hmM : m0 ≤ M) (hε : 0 ≤ ε) (hwl : 0 < wl) (l : SmallF W s ε)
    (hyp : ∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0))
    (hvT : ∀ T, VoteEqL (W.cut T cT) (cutS s T) plain (zT T) (aT T))
    (hsT : ∀ T, SlopesL (W.cut T cT) plain (zT T) (aT T))
    (hbd : ∀ T n, Inner (W.cut T cT) n → m0 ≤ zT T n 0 ∧ zT T n 0 ≤ M)
    (hbox : ∀ T, ∃ MM, zT T ∈ ZBox (W.cut T cT) MM ch)
    (hnb : ∀ T n, (1 - W.P.δ ≤ (nums (W.cut T cT) plain (zT T)).1 n ∧
        (nums (W.cut T cT) plain (zT T)).1 n ≤ R) ∧
      ∀ j, W.lq * W.ℓ j * wl ≤ lift (histTree S T) (cutS s T) (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2 j n) :
    ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), AllocF W s cT z a ∧ SlopesF W cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ z ∈ ZBox (W.full cT) M ch ∧
      VHypT (W.full cT) lbar M ch (fun _ => m0) := by
  have hfull := full_hyp h hyp
  set A := M + ε with hA
  have hlq := W.keep.lq_pos
  have hlq1 := W.keep.lq_le
  have hsum : ∀ n, ∑ j, s j n ≤ ε := fun n => by
    refine (sum_le_sum fun j _ => l.small j n).trans ?_
    rw [← mul_sum, ← mul_sum, show ∑ j, W.ℓ j = 1 from hb.ℓ_sum, mul_one]
    exact mul_le_of_le_one_right hε hlq1
  have hsj : ∀ j n, s j n ≤ ε := fun j n =>
    (single_le_sum (f := fun j => s j n) (fun i _ => l.lims.nonneg i n) (mem_univ j)).trans (hsum n)
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈
      Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i) := fun T m hm i => by
    have h1 := hbd T m (inner_cut hm)
    obtain ⟨MM, h2⟩ := hbox T
    fin_cases i
    · exact h1
    · exact (h2 m).2.1
    · exact (h2 m).2.2.1
    · exact (h2 m).2.2.2
  have haT : ∀ T j (m : Hist S T), m.1.val < T → aT T j m ∈ Set.Icc (-A) A := fun T j m hm => by
    have h1 : ∀ i, 0 ≤ aT T i m + s i (emb T m) := fun i => by
      have h2 : 0 ≤ aT T i m + cutS s T i m := (((hvT T).best i).1 m).1
      rwa [cutS_in hm] at h2
    have h2 := (hvT T).clear m
    have h3 := hbd T m (inner_cut hm)
    have h4 := single_le_sum (f := fun i => aT T i m + s i (emb T m)) (fun i _ => h1 i) (mem_univ j)
    simp only [sum_add_distrib, ← h2] at h4
    constructor <;> linarith [h1 j, hsj j (emb T m), hsum (emb T m), l.lims.nonneg j (emb T m)]
  have hA0 : 0 ≤ A := by linarith
  set zE : ℕ → Plan (IHist S) := fun T n i =>
    if hn : n.1 < T then zT T (cutN T n hn.le) i else W.zlo m0 cT n i with hzE
  set aE : ℕ → I → IHist S → ℝ := fun T j n =>
    if hn : n.1 < T then aT T j (cutN T n hn.le) else 0 with haE
  let r0 : Hist S 0 := ⟨⟨0, Nat.succ_pos 0⟩, Fin.elim0⟩
  have hlohi : ∀ n i, W.zlo m0 cT n i ≤ W.zhi M ch n i := by
    intro n i
    fin_cases i
    · exact hmM
    · exact (hyp 0).cl_le r0
    · exact W.keep.lo_le hb.tlo_le n
    · show (0 : ℝ) ≤ 1; norm_num
  have hzEm : ∀ T n i, zE T n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i) := fun T n i => by
    simp only [hzE]
    split_ifs with hn
    · exact hmem T (cutN T n hn.le) hn i
    · exact ⟨le_rfl, hlohi n i⟩
  have haEm : ∀ T j n, aE T j n ∈ Set.Icc (-A) A := fun T j n => by
    simp only [haE]
    split_ifs with hn
    · exact haT T j (cutN T n hn.le) hn
    · exact ⟨by linarith, hA0⟩
  obtain ⟨φ, hφ, a, z, hzm, hla, hzc⟩ : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (a : I → IHist S → ℝ) (z : Plan (IHist S)),
        (∀ n i, z n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) ∧
        (∀ j n, Tendsto (fun q => aE (φ q) j n) atTop (𝓝 (a j n))) ∧
        ∀ n i, Tendsto (fun q => zE (φ q) n i) atTop (𝓝 (z n i)) := by
    have hK : IsCompact ((Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : IHist S =>
        Set.Icc (-A) A) ×ˢ Set.pi Set.univ fun n : IHist S => Set.pi Set.univ fun i : Fin 4 =>
          Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) :=
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
        (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
    obtain ⟨⟨a, z⟩, ⟨-, hz⟩, φ, hφ, hl⟩ := hK.tendsto_subseq (x := fun T => (aE T, zE T))
      fun T => ⟨fun j _ n _ => haEm T j n, fun n _ i _ => hzEm T n i⟩
    exact ⟨φ, hφ, a, z, fun n i => hz n trivial i trivial, fun j n =>
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hl) j) n,
      fun n i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hl) n) i⟩
  set zc : ℕ → Plan (IHist S) := fun q => zE (φ q) with hzcd
  have hev : ∀ n : IHist S, ∀ᶠ q in atTop, n.1 < φ q := fun n =>
    eventually_atTop.2 ⟨n.1 + 1, fun q hq => lt_of_lt_of_le (show n.1 < q by omega) (hφ.id_le q)⟩
  have hhere : ∀ q (m : Hist S (φ q)), m.1.val < φ q → ∀ i,
      zc q (emb (φ q) m) i = zT (φ q) m i := fun q m hm i => by
    simp only [hzcd, hzE]
    rw [dite_eq_left (show (emb (φ q) m).1 < φ q from hm)]; rfl
  have hAg : ∀ q (m : Hist S (φ q)), m.1.val < φ q → Agree (zT (φ q)) (zc q) m0 M m := by
    intro q m hq
    refine ⟨hhere q m hq, ⟨(hmem _ m hq 0).1, (hmem _ m hq 0).2⟩, fun p hp => ?_⟩
    have hr : m.1.val = p.1.val + 1 := (histTree S (φ q)).rank_par _ _ hp
    have hp' : p.1.val < φ q := by omega
    exact ⟨hhere q p hp', (hmem _ p hp' 0).1, (hmem _ p hp' 0).2⟩
  have hBox : ∀ {w : Plan (IHist S)}, (∀ n i, w n i ∈ Set.Icc (W.zlo m0 cT n i) (W.zhi M ch n i)) →
      w ∈ ZBox (W.full cT) M ch := fun {w} hw n =>
    ⟨⟨hm0.le.trans (hw n 0).1, (hw n 0).2⟩, hw n 1, hw n 2, hw n 3⟩
  have hzcB : ∀ q, zc q ∈ ZBox (W.full cT) M ch := fun q => hBox (hzEm _)
  have hzB : z ∈ ZBox (W.full cT) M ch := hBox hzm
  have hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n => hzm n 0
  have hzct : Tendsto zc atTop (𝓝 z) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun i => hzc n i
  have hzw : Tendsto zc atTop (𝓝[ZBox (W.full cT) M ch] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hzct, Eventually.of_forall hzcB⟩
  have hnums := ((nums_cont (MM := M) hfull).continuousWithinAt hzB).tendsto.comp hzw
  obtain ⟨hnp, hcp⟩ := nums_hold_plain (V := W.full cT) (ψ := fun _ => m0) (M := M) (z := z)
    fun n _ => hband n
  have hrl : ∀ n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q)
      (nums (W.cut (φ q) cT) plain (zT (φ q))).1 n) atTop (𝓝 (W.r cT z n)) := fun n => by
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).1 n) atTop
        (𝓝 ((nums (W.full cT) (hold (fun _ => m0) M) z).1 n)) :=
      tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hnums) n
    rw [hnp] at t2
    refine t2.congr' ?_
    filter_upwards [hev n] with q hq
    rw [ext_cut _ hq.le]
    exact (nums_loc (hAg q (cutN (φ q) n hq.le) hq) hq).1
  have hyl : ∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q)
      ((nums (W.cut (φ q) cT) plain (zT (φ q))).2 j) n) atTop (𝓝 (W.y cT z j n)) := fun j n => by
    have t2 : Tendsto (fun q => (nums (W.full cT) (hold (fun _ => m0) M) (zc q)).2 j n) atTop
        (𝓝 ((nums (W.full cT) (hold (fun _ => m0) M) z).2 j n)) :=
      tendsto_pi_nhds.1 (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp hnums) j) n
    rw [hnp] at t2
    refine t2.congr' ?_
    filter_upwards [hev n] with q hq
    rw [ext_cut _ hq.le]
    exact (nums_loc (hAg q (cutN (φ q) n hq.le) hq) hq).2 j
  have hla' : ∀ j n, Tendsto (fun q => CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop
      (𝓝 (a j n)) := fun j n => by
    refine (hla j n).congr' ?_
    filter_upwards [hev n] with q hq
    rw [ext_cut _ hq.le]
    simp only [haE]; rw [dite_eq_left hq]
  have hclear : ∀ n, z n 0 = ∑ j, a j n := fun n => by
    have t2 : Tendsto (fun q => ∑ j, CompleteLoopTreeInf.ext (φ q) (aT (φ q) j) n) atTop
        (𝓝 (∑ j, a j n)) := tendsto_finsetSum _ fun j _ => hla' j n
    refine tendsto_nhds_unique (hzc n 0) (t2.congr' ?_)
    filter_upwards [hev n] with q hq
    refine Eq.trans ?_ (((hAg q (cutN (φ q) n hq.le) hq).here 0).trans ((hvT _).clear _)).symm
    exact sum_congr rfl fun j _ => ext_cut _ hq.le
  have hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n := fun n => by
    have hco := ((capOut_cont (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw
    rw [hcp] at hco
    refine tendsto_nhds_unique (hzc n 1) (hco.congr' ?_)
    filter_upwards [hev n] with q hq
    refine Eq.trans ?_ (((hAg q (cutN (φ q) n hq.le) hq).here 1).trans ((hvT _).build _)).symm
    exact capOut_loc (hAg q (cutN (φ q) n hq.le) hq) hq
  -- plans stay best
  have hπ : ∀ j n, 0 < (W.house cT).π j n := fun j n =>
    mul_pos (pow_pos (hb.reg.β_pos j) _) (h.pr_pos n)
  set Y := lift (itree S) s (W.r cT z) (W.y cT z) with hY
  have hplan : ∀ j, Limits (W.house cT) j (fun n => a j n + s j n) ∧
      (∀ n, 0 < cN (W.house cT) (W.r cT z) Y j (fun n => a j n + s j n) n) ∧
      ∀ b, Limits (W.house cT) j b → (∀ n, 0 < cN (W.house cT) (W.r cT z) Y j b n) →
        ∀ ε > 0, ∀ᶠ N in atTop, dsum N (fun n => (W.house cT).π j n
            * crraUtility (W.σ j) (cN (W.house cT) (W.r cT z) Y j b n))
          ≤ dsum N (fun n => (W.house cT).π j n
            * crraUtility (W.σ j) (cN (W.house cT) (W.r cT z) Y j (fun n => a j n + s j n) n)) + ε :=
      fun j => by
    have hy0 : 0 ≤ W.lq * W.ℓ j * wl := mul_nonneg (mul_nonneg hlq.le (hb.ℓ_nonneg j)) hwl.le
    obtain ⟨pl, low, Q, hp1, hp2, hp3, hp4⟩ := safe_plan hb h cT (yl := W.lq * W.ℓ j * wl)
      (fun e => mul_pos (mul_pos hlq e) hwl) hy0 (hj j)
    exact CompleteLoopTreeCatch.catch_limit (E := W.house cT) (j := j) (σ := W.σ j) rfl
      (hb.σ_gt_one j) (hπ j)
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) (sub_nonneg.mpr hb.reg.δ_le_one) hφ
      (rT := fun T => (nums (W.cut T cT) plain (zT T)).1)
      (yT := fun T => lift (histTree S T) (cutS s T) (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2)
      (aT := fun T n => aT T j n + cutS s T j n)
      (fun T n => (sub_nonneg.mpr hb.reg.δ_le_one).trans (hnb T n).1.1)
      (fun T n => hy0.trans ((hnb T n).2 j))
      (fun T => (hvT T).best j) (r := W.r cT z)
      (y := Y) (a := fun n => a j n + s j n) hrl
      (fun n => by
        have t := ((hyl j n).sub ((hrl n).mul_const (bef (itree S) s j n))).add_const (s j n)
        refine t.congr' ?_
        filter_upwards [hev n] with q hq
        rw [ext_cut _ hq.le, ext_cut _ hq.le, ext_cut _ hq.le]
        unfold lift
        rw [bef_cut, cutS_in (show (cutN (φ q) n hq.le).1.val < φ q from hq)]; rfl)
      (fun n => by
        refine ((hla' j n).add_const (s j n)).congr' ?_
        filter_upwards [hev n] with q hq
        rw [ext_cut _ hq.le, ext_cut _ hq.le,
          cutS_in (show (cutN (φ q) n hq.le).1.val < φ q from hq)]; rfl)
      hp1 hp2 (fun T n => hp3 _ _ _ (hnb T n).1.1 ((hnb T n).2 j)) hp4
  have hcl : ∀ j (b : IHist S → ℝ) n, cN (W.house cT) (W.r cT z) Y j (fun n => b n + s j n) n
      = cN (W.house cT) (W.r cT z) (W.y cT z) j b n := fun j b n =>
    cN_lift (T := W.house cT) (a := fun _ => b) j n
  have hpos : ∀ j n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j (a j) n := fun j n => by
    rw [← hcl]; exact (hplan j).2.1 n
  refine ⟨z, a,
    { limits := fun j => (hplan j).1
      pos := hpos
      best := fun j b hl hp η hη => ?_
      clear := hclear
      build := hbuild
      split_mem := fun n => hzm n 2
      share_mem := fun n => hzm n 3 },
    slopesF_of_limit hφ hsT hhere hAg hzc hzcB hla' hpos hband hzB hfull, hband, hzB, hfull⟩
  have e : ∀ p : IHist S → ℝ, (∀ n, 0 < cN (W.house cT) (W.r cT z) (W.y cT z) j p n) → ∀ N,
      valN (W.at cT z (W.y cT z)) 0 j p N = dsum N fun n => (W.house cT).π j n
        * crraUtility (W.σ j) (cN (W.house cT) (W.r cT z) Y j (fun n => p n + s j n) n) :=
    fun p hp N => dsum_congr fun n _ => by rw [hcl]; exact congrArg _ (crraE_eq (hp n))
  filter_upwards [(hplan j).2.2 _ hl (fun n => by rw [hcl]; exact hp n) η hη] with N hN
  rw [e b hp, e (a j) (hpos j)]; exact hN

end Limit

/-! ## No decisive coalition gains -/

section NoGain

variable [Fintype S] {W : VInf S I κ J} {c : ℝ} {sl : I → IHist S → ℝ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **A household that gains has a positive income gain at its own marginal utility (PROVED)**,
also when it owes. -/
theorem gainF_pos (hA : AllocF W sl c z a) (hσ : ∀ j, 1 < W.σ j)
    (hπ : ∀ j n, 0 < (W.house c).π j n) (hκ : ∀ n, W.kap n = 0 ∨ W.kap n = 1) {j : I}
    {n : IHist S} {y' : I → IHist S → ℝ} {N0 : ℕ}
    (hg0 : ∀ k : IHist S, N0 ≤ k.1 → y' j k - W.y c z j k = 0) (hG : GainsF W sl c z a j n y') :
    0 < dsum N0 (fun k => mu (W.full c) plain z a j k * (y' j k - W.y c z j k)) := by
  classical
  obtain ⟨b, hbl, -, hbp, η, hη, hfr⟩ := hG
  set g : IHist S → ℝ := fun k => y' j k - W.y c z j k with hgdef
  set Y := lift (itree S) sl (W.r c z) (W.y c z) with hY
  set E := W.at c z Y with hE
  set y'' : I → IHist S → ℝ := fun i k => Y i k + if i = j then g k else 0 with hy''
  have hcl : ∀ (p : IHist S → ℝ) k, cN (W.house c) (W.r c z) Y j (fun n => p n + sl j n) k
      = cN (W.house c) (W.r c z) (W.y c z) j p k := fun p k =>
    cN_lift (T := W.house c) (a := fun _ => p) j k
  have hEu : incomeUp E j g = atNum (W.house c) (W.r c z) y'' := rfl
  have hcy : ∀ k, cN (W.house c) (W.r c z) y'' j (fun n => b n + sl j n) k
      = cN (W.house c) (W.r c z) y' j b k := fun k => by
    have h1 := hcl b k
    unfold cN at h1 ⊢
    simp only [hy'', hgdef, ↓reduceIte]
    linarith
  have hbpos : ∀ k, 0 < cnsA (incomeUp E j g) 0 j (fun n => b n + sl j n) k := fun k => by
    rw [hEu, cN_eq, hcy]; exact hbp k
  have hbf : Feasible (incomeUp E j g) 0 j (fun n => b n + sl j n) := by
    rw [hEu]
    exact (feasible_iff hκ fun k => by rw [hcy]; exact hbp k).2 hbl
  have hval : ∀ N, valN (incomeUp E j g) 0 j (fun n => b n + sl j n) N = valN (W.at c z y') 0 j b N :=
    fun N => dsum_congr fun k _ => by
      show _ * _ = _ * _
      rw [hEu, cN_eq, at_eq, cN_eq, hcy]; rfl
  have hvE : ∀ (p : IHist S → ℝ) N, valN E 0 j (fun n => p n + sl j n) N
      = valN (W.at c z (W.y c z)) 0 j p N := fun p N => dsum_congr fun k _ => by
    show _ * _ = _ * _
    rw [hE, at_eq, cN_eq, at_eq, cN_eq, hcl]; rfl
  have hσ0 : ∀ j, 0 < W.σ j := fun j => by linarith [hσ j]
  have hpos' : ∀ k, 0 < cN (W.house c) (W.r c z) Y j (fun n => a j n + sl j n) k := fun k => by
    rw [hcl]; exact hA.pos j k
  have hgb := gain_bound (E := E) (X := 0) (j := j) (a := fun n => a j n + sl j n) (g := g) (N0 := N0)
    (du := fun x => x ^ (-W.σ j)) (hπ j)
    (fun k => by show 0 ≤ W.kap k; rcases hκ k with e | e <;> simp [e])
    (fun x hx y hy => by
      show crraE (W.σ j) y ≤ crraE (W.σ j) x + x ^ (-W.σ j) * (y - x)
      rw [crraE_eq hx, crraE_eq hy]
      exact (crra_supergradient_general (hσ0 j) (by linarith [hσ j]) hx).2 y hy)
    (fun k _ => Real.continuousAt_rpow_const _ _ (Or.inl (hpos' k).ne'))
    hg0 (fun k _ => hκ k) ((feasible_iff hκ hpos').2 (hA.limits j)) hpos'
    (fun b' hb' hbp' ε hε => by
      have e : b' = fun n => (b' n - sl j n) + sl j n := by funext n; ring
      have hbp2 : ∀ k, 0 < cN (W.house c) (W.r c z) (W.y c z) j (fun n => b' n - sl j n) k :=
        fun k => by rw [← hcl, ← e]; exact hbp' k
      have hl2 := (feasible_iff hκ hbp').1 hb'
      rw [e] at hl2
      rw [e]
      simp only [hvE]
      exact hA.best j _ hl2 hbp2 ε hε) hbf hbpos
  obtain ⟨N, h1, h2⟩ := (hfr.and_eventually (hgb (η / 2) (half_pos hη))).exists
  rw [hval, hvE] at h2
  have hD : dsum N0 (fun k => E.π j k * ((fun x => x ^ (-W.σ j))
      (cnsA E 0 j (fun n => a j n + sl j n) k) * g k))
      = dsum N0 (fun k => mu (W.full c) plain z a j k * (y' j k - W.y c z j k)) :=
    dsum_congr fun k _ => by
      have e1 : cnsA E 0 j (fun n => a j n + sl j n) k
        = cN (W.house c) (W.r c z) (W.y c z) j (a j) k := hcl (a j) k
      simp only [e1]
      show (W.full c).P.β j ^ (W.full c).tr.rank k * (W.full c).pr k
          * (cN (frame (W.full c) fun j => crraUtility ((W.full c).σ j)) (nums (W.full c) plain z).1
            (nums (W.full c) plain z).2 j (a j) k ^ (-(W.full c).σ j) * g k) = _
      simp only [hgdef]; unfold mu; ring
  rw [hD] at h2
  linarith

/-- Who owes brings in a debt no larger than the limit. -/
theorem oweF_le {lbar M ch m0 : ℝ} (hA : AllocF W sl c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (j : I) (n : IHist S) :
    -bef (W.full c).tr sl j n ≤ ain (fr (W.full c)) j (a j) n := by
  have h1 : 0 ≤ ain (fr (W.full c)) j (fun n => a j n + sl j n) n := by
    unfold ain
    rcases (fr (W.full c)).tr.par n with _ | m
    · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
    · exact (hA.limits j m).1
  rw [ain_lift] at h1
  have h2 : bef (fr (W.full c)).tr sl j n = bef (W.full c).tr sl j n := rfl
  linarith

omit [Fintype S] in
theorem kFl_ge {lbar M ch m0 : ℝ} (_hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hmK : m0 ≤ W.P.K0) (n : IHist S) : m0 ≤ kFl (W.full c) (fun _ => m0) n := by
  unfold kFl
  rcases (W.full c).tr.par n with _ | i
  · exact hmK
  · exact le_rfl

/-- **No decisive group is better off with another split (PROVED)**, when better off means that the
change in income is worth something at positive weights `m`. -/
theorem split_no_move_at {lbar M ch m0 : ℝ} {m : I → IHist S → ℝ} (hm : ∀ i k, 0 < m i k)
    (hup : ∀ n G, 0 < W.lam n → VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
      (∀ i ∈ G, 0 < W.lab i n - xN (W.full c) plain z a n i) → z n 2 = W.hi n)
    (hdown : ∀ n G, 0 < W.lam n → VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
      (∀ i ∈ G, W.lab i n - xN (W.full c) plain z a n i < 0) → z n 2 = W.lo n)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ∀ G : Finset I,
      VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
      ¬ ∀ i ∈ G, 0 < dsum (n.1 + 1) (fun k => m i k
        * (ySplit (W.full c) plain z a n τ i k - W.y c z i k)) := by
  classical
  intro n τ hτ G hG hgain
  have hk : kN (W.full c) plain z = kN (W.full c) (hold (fun _ => m0) M) z :=
    (kN_plain (V := W.full c) fun n _ => hband n).symm
  have hy : 0 < yN (W.full c) plain z n := by
    unfold yN; rw [hk]; exact yN_pos hfull hzB n
  suffices hall : ∀ i ∈ G, 0 < (τ - z n 2) * ((W.full c).lam n * yN (W.full c) plain z n
      * (m i n * (W.lab i n - xN (W.full c) plain z a n i))) by
    have hne := decisive_nonempty (W.keep.quota hfull.quota n) (fun i => le_max_left _ _) hG
    have hl : 0 < (W.full c).lam n := by
      obtain ⟨i, hi⟩ := hne
      refine lt_of_le_of_ne (hfull.lam_nonneg n) fun e => ?_
      have := hall i hi
      rw [← e] at this
      simp at this
    exact ballot_of_slopes hne hτ (mul_nonneg hl.le hy.le) 
      (fun h => hup n G hl hG fun i hi => pos_of_mul_pos_right (h i hi) (hm i n).le)
      (fun h => hdown n G hl hG fun i hi => neg_of_mul_neg_right (h i hi) (hm i n).le) hall
  intro i hi
  have hz0 : ∀ k, k ≠ n → ySplit (W.full c) plain z a n τ i k - W.y c z i k = 0 := fun k hkn => by
    unfold ySplit VInf.y; rw [ite_eq_right hkn]; ring
  have h1 := hgain i hi
  rw [dsum_one (n := n) (by omega) _ fun k hkn => by rw [hz0 k hkn, mul_zero]] at h1
  refine h1.trans_le (le_of_eq ?_)
  unfold ySplit VInf.y; rw [ite_eq_left rfl]
  show _ = _ * (_ * (_ * ((W.full c).lab i n - _)))
  ring

/-- **No decisive group is better off with another split (PROVED)**, when better off means that the
change in income is worth something at the member's own marginal utility. -/
theorem split_no_move {lbar M ch m0 : ℝ} (hp : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    (hs : SlopesF W c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ∀ G : Finset I,
      VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
      ¬ ∀ i ∈ G, 0 < dsum (n.1 + 1) (fun k => mu (W.full c) plain z a i k
        * (ySplit (W.full c) plain z a n τ i k - W.y c z i k)) := by
  have hmu : ∀ j k, 0 < mu (W.full c) plain z a j k := fun j k =>
    mul_pos (mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k)) (Real.rpow_pos_of_pos (hp j k) _)
  exact split_no_move_at hmu
    (fun n G hl hG h => hs.split_up n G hl hG fun i hi => mul_pos (hmu i n) (h i hi))
    (fun n G hl hG h => hs.split_down n G hl hG fun i hi => mul_neg_of_pos_of_neg (hmu i n) (h i hi))
    hfull hzB hband

/-- **No split beats the one in force (PROVED)**, with loans and no last date. -/
theorem split_unbeatenF {lbar M ch m0 : ℝ} (hA : AllocF W sl c z a) (hs : SlopesF W c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n), ¬ MovesF W sl c z a n (ySplit (W.full c) plain z a n τ) := by
  classical
  rintro n τ hτ ⟨G, hG, hgain⟩
  refine split_no_move hA.pos hs hfull hzB hband n τ hτ G hG fun i hi =>
    gainF_pos hA hfull.σ_gt_one (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
      hfull.kap_open (fun k hk => ?_) (hgain i hi)
  unfold ySplit VInf.y
  rw [ite_eq_right fun e => by rw [e] at hk; omega]; ring

/-- What one more unit of investment is worth at the weights `m`. -/
noncomputable def dInvAt (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a m : I → IHist S → ℝ) (n : IHist S) (j : I) : ℝ :=
  -(m j n * xN (W.full c) plain z a n j)
    + ∑ s, m j (ich n s) * mInc (W.full c) plain z a (ich n s) j / W.bc

/-- **No decisive group is better off with another investment (PROVED)**, in the same sense. -/
theorem invest_no_move_at [Nonempty S] {lbar M ch m0 : ℝ} {m : I → IHist S → ℝ} (hm : ∀ i k, 0 < m i k)
    (hbuild : ∀ n, z n 1 = capOut (W.full c) plain z n)
    (howe : ∀ j n, -bef (W.full c).tr sl j n ≤ ain (fr (W.full c)) j (a j) n)
    (hup : ∀ n G, 0 < topN (W.full c) plain z n - baseN (W.full c) z n → VotingPower.Decisive ((W.rl n).weights
      (vw (W.full c) plain z a n)) (W.rl n).quota G → (∀ i ∈ G, 0 < dInvAt W c z a m n i) → z n 3 = 1)
    (hdown : ∀ n G, 0 < topN (W.full c) plain z n - baseN (W.full c) z n → VotingPower.Decisive ((W.rl n).weights
      (vw (W.full c) plain z a n)) (W.rl n).quota G → (∀ i ∈ G, dInvAt W c z a m n i < 0) → z n 3 = 0)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ G : Finset I,
      VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
      ¬ ∀ i ∈ G, 0 < dsum (n.1 + 2) (fun k => m i k
        * (yInv (W.full c) plain z a n θ i k - W.y c z i k)) := by
  classical
  intro n θ hθ G hG hgain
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
  suffices hall : ∀ i ∈ G, 0 < (θ - z n 3) * (max 0 (topN (W.full c) plain z n - baseN (W.full c) z n)
      * dInvAt W c z a m n i) by
    have hne := decisive_nonempty (W.keep.quota hfull.quota n) (fun i => le_max_left _ _) hG
    have hJ : 0 < topN (W.full c) plain z n - baseN (W.full c) z n := by
      obtain ⟨i, hi⟩ := hne
      refine lt_of_le_of_ne hJ0 fun e => ?_
      have := hall i hi
      rw [← e] at this
      simp at this
    exact ballot_of_slopes hne hθ (le_max_left _ _) (hup n G hJ hG)
      (hdown n G hJ hG) hall
  intro i hi
  set g : IHist S → ℝ := fun k => yInv (W.full c) plain z a n θ i k - W.y c z i k with hgdef
  have hpar : ∀ k : IHist S, ipar k = some n → k.1 = n.1 + 1 := fun k e => (itree S).rank_par k n e
  have hzero : ∀ k, k ≠ n → ipar k ≠ some n → g k = 0 := fun k h1 h2 => by
    simp only [hgdef]
    unfold yInv VInf.y
    rw [ite_eq_right h1, ite_eq_right (show ¬ (W.full c).tr.par k = some n from h2)]
    ring
  have h1 := hgain i hi
  change 0 < dsum (n.1 + 2) (fun k => m i k * g k) at h1
  rw [dsum_two (n := n) (by omega) _ fun k h1 h2 => by
    show _ * g k = 0
    rw [hzero k h1 h2, mul_zero]] at h1
  change 0 < m i n * g n
    + ∑ s, m i (ich n s) * g (ich n s) at h1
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
  · exfalso
    have hct : capTh (W.full c) plain z n θ = capTh (W.full c) plain z n (z n 3) := by
      unfold capTh; rw [hspn, hspn, ← hJ]; ring
    rw [hgn, hiN, ← hJ] at h1
    simp only [hgc, hct, sub_self, mul_zero, sum_const_zero, add_zero] at h1
    exact lt_irrefl _ h1
  · rw [max_eq_right hJ.le]
    have hle : ∀ s, m i (ich n s) * g (ich n s)
        ≤ m i (ich n s)
          * (mInc (W.full c) plain z a (ich n s) i * ((θ - z n 3) * Jn / W.bc)) := fun s => by
      refine mul_le_mul_of_nonneg_left ?_ (hmu _).le
      have := incL_le hfull hzB hl (by norm_num) hm0 (fun k => kFl_ge hfull hmK k) hcap
        (show (W.full c).tr.par (ich n s) = some n from ipar_ich n s) (by rw [hte]; exact hJ) hθ i
        (howe i _)
      rw [hcte, hince, hmie, hte] at this
      rw [hgc]; exact this
    have h2 := h1.trans_le (add_le_add le_rfl (sum_le_sum fun s _ => hle s))
    rw [hgn, hiN] at h2
    refine h2.trans_le (le_of_eq ?_)
    unfold dInvAt
    rw [mul_add, mul_add, mul_sum, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun s _ => ?_
      show _ = _ * (Jn * (m i (ich n s)
        * mInc (W.full c) plain z a (ich n s) i / W.bc))
      ring

/-- **No decisive group is better off with another investment (PROVED)**, in the same sense. -/
theorem invest_no_move [Nonempty S] {lbar M ch m0 : ℝ} (hA : AllocF W sl c z a)
    (hs : SlopesF W c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ G : Finset I,
      VotingPower.Decisive ((W.rl n).weights (vw (W.full c) plain z a n)) (W.rl n).quota G →
      ¬ ∀ i ∈ G, 0 < dsum (n.1 + 2) (fun k => mu (W.full c) plain z a i k
        * (yInv (W.full c) plain z a n θ i k - W.y c z i k)) :=
  invest_no_move_at (fun j k => mul_pos (mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
      (Real.rpow_pos_of_pos (hA.pos j k) _)) hA.build (oweF_le hA hfull) hs.invest_up hs.invest_down hfull hl hm0 hmK hzB hband

/-- **No investment share beats the one in force (PROVED)**, with loans and no last date. -/
theorem invest_unbeatenF [Nonempty S] {lbar M ch m0 : ℝ} (hA : AllocF W sl c z a)
    (hs : SlopesF W c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0))
    (hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) sl) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesF W sl c z a n (yInv (W.full c) plain z a n θ) := by
  classical
  rintro n θ hθ ⟨G, hG, hgain⟩
  refine invest_no_move hA hs hfull hl hm0 hmK hzB hband n θ hθ G hG fun i hi =>
    gainF_pos hA hfull.σ_gt_one (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
      hfull.kap_open (fun k hk => ?_) (hgain i hi)
  unfold yInv VInf.y
  rw [ite_eq_right fun e => by rw [e] at hk; omega,
    ite_eq_right (show ¬ (W.full c).tr.par k = some n from fun e => by
      have : k.1 = n.1 + 1 := (itree S).rank_par k n e
      omega)]
  ring

end NoGain

/-! ## The headline -/

/-- **The band, the bound on limits and what they give (PROVED).** This is `small_limit_loop`
with the standing conditions kept, for later use. -/
theorem small_limit_data [Nonempty I] {D : VData I κ J}
    {lbar : ℝ} (hb : VoteBase D lbar) (k : ℕ)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ m0 M cT ch ε, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < cT ∧ 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar k → VHypT (W.full cT) lbar M ch (fun _ => m0) ∧ ∀ s, SmallF W s ε →
        LoanOK (W.full cT) lbar M m0 4 (fun _ => m0) s ∧
        ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), VoteEqF W s cT z a ∧
          (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ z ∈ ZBox (W.full cT) M ch := by
  obtain ⟨m0, M, cT, ch, ε, R, wl, h1, h2, h3, h4, h5, h6, H⟩ := loans_on_every_tree.{u} hb k
  refine ⟨m0, M, cT, ch, ε, h1, h2, h3, h4, h5, fun S _ _ _ W hW h => ?_⟩
  subst hW
  have hT := fun T => H (Hist S T) (W.cut T cT) rfl rfl (cut_ok h T cT)
  have hyp := fun T => (hT T).1
  refine ⟨full_hyp h hyp, fun s l => ?_⟩
  have hs := fun T => (hT T).2 (cutS s T) (cut_small l h5.le hb.ℓ_nonneg T cT)
  choose zT aT hvT hsT hbd hbox hnb using fun T => (hs T).2
  obtain ⟨z, a, hA, hS, hband, hzB, hfull⟩ := loans_limit hb h hj h1 (h2.trans h3) h5.le h6 l hyp
    hvT hsT hbd hbox hnb
  have hl : LoanOK (W.full cT) lbar M m0 4 (fun _ => m0) s :=
    { nonneg := l.lims.nonneg
      carry := fun j n => by
        have h7 := (hs n.1).1.carry j (cutN n.1 n le_rfl)
        rw [← cFl_loc W cT n.1, ← kFl_loc W cT m0 n.1] at h7
        rw [show bef (W.cut n.1 cT).tr (cutS s n.1) j (cutN n.1 n le_rfl)
          = bef (itree S) s j n from bef_cut n.1 j (cutN n.1 n le_rfl)] at h7
        exact h7 }
  exact ⟨hl, z, a,
    { toAllocF := hA
      split_unbeaten := split_unbeatenF hA hS hfull hzB hband
      invest_unbeaten := invest_unbeatenF hA hS hfull hl h1 h2 hzB hband }, hband, hzB⟩

/-- **Loans in the core with no last date (PROVED).** Technology, patience, labour, the bound
on the levy and a bound `k` on closures in a row give one band for capital and one `ε > 0`.
They serve every finite set of shocks and its tree with no last date, and all limits up to `ε` times a
household's labour. For each there is a vote equilibrium in which nobody owes more than the
limit, and all claims less all debts add up to capital. -/
theorem small_limit_loop [Nonempty I] {D : VData I κ J}
    {lbar : ℝ} (hb : VoteBase D lbar) (k : ℕ)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) :
    ∃ m0 M cT ch ε, 0 < m0 ∧ 0 < cT ∧ 0 < ε ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J), W.toVData = D →
      InfOK W lbar k → ∀ s, SmallF W s ε → ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ),
        VoteEqF W s cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
        ∀ j n, -s j n ≤ a j n := by
  obtain ⟨m0, M, cT, ch, ε, h1, -, -, h4, h5, H⟩ := small_limit_data.{u} hb k hj
  refine ⟨m0, M, cT, ch, ε, h1, h4, h5, fun S _ _ _ W hW h s l => ?_⟩
  obtain ⟨-, z, a, hv, hband, hzB⟩ := (H S W hW h).2 s l
  exact ⟨z, a, hv, hband, fun n => (hzB n).2.1, fun j n => by linarith [(hv.limits j n).1]⟩

end CompleteLoopBorrowForever

#print axioms CompleteLoopBorrowForever.zero_is_core_inf
#print axioms CompleteLoopBorrowForever.cutS_in
#print axioms CompleteLoopBorrowForever.bef_cut
#print axioms CompleteLoopBorrowForever.cut_small
#print axioms CompleteLoopBorrowForever.cutN_emb
#print axioms CompleteLoopBorrowForever.emb_cutN
#print axioms CompleteLoopBorrowForever.slopes_tend
#print axioms CompleteLoopBorrowForever.slopesF_of_limit
#print axioms CompleteLoopBorrowForever.loans_limit
#print axioms CompleteLoopBorrowForever.gainF_pos
#print axioms CompleteLoopBorrowForever.oweF_le
#print axioms CompleteLoopBorrowForever.kFl_ge
#print axioms CompleteLoopBorrowForever.split_no_move_at
#print axioms CompleteLoopBorrowForever.split_no_move
#print axioms CompleteLoopBorrowForever.split_unbeatenF
#print axioms CompleteLoopBorrowForever.invest_no_move_at
#print axioms CompleteLoopBorrowForever.invest_no_move
#print axioms CompleteLoopBorrowForever.invest_unbeatenF
#print axioms CompleteLoopBorrowForever.small_limit_data
#print axioms CompleteLoopBorrowForever.small_limit_loop
