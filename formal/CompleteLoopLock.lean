/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowForever
import CompleteLoopGrant

/-!
HEADER
-/

namespace CompleteLoopLock

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopTreeInf CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy
  CompleteLoopVoteTree CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopVoteTreeCut
open CompleteLoopTreeRange (flat flat_cont flat_mono flat_sconc flat_eq flat_le exists_low
  exists_pos_le Btop_nonneg)
open CompleteLoopTreeRangeInfinite (ich ipar_ich crraE crraE_eq)
open CompleteLoopTreeGain (incomeUp gain_bound)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever

universe u w

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## What is locked -/

/-- What is locked out of node `n`, with `m` steps of history read. -/
noncomputable def lockN (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (δ g : ℝ) : ℕ → Nd → ℝ
  | 0, _ => 0
  | m + 1, n => (1 - δ) * (match tr.par n with
      | none => 0
      | some i => lockN tr kap δ g m i) + kap n * g

/-- **What each household has locked out of node `n`.** Where financing is open `g` of claims is added.
What was locked before wears down as capital does. Nothing is locked at the start. -/
noncomputable def lock (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (δ g : ℝ) (n : Nd) : ℝ :=
  lockN tr kap δ g (tr.rank n + 1) n

/-- What is locked when node `n` is reached. -/
noncomputable def lockIn (tr : CompleteLoopTree.Tree Nd) (kap : Nd → ℝ) (δ g : ℝ) (n : Nd) : ℝ :=
  match tr.par n with
  | none => 0
  | some i => lock tr kap δ g i

section Lock

variable {tr : CompleteLoopTree.Tree Nd} {kap : Nd → ℝ} {δ g : ℝ}

/-- **The law of the lock (PROVED).** -/
theorem lock_eq (n : Nd) : lock tr kap δ g n = (1 - δ) * lockIn tr kap δ g n + kap n * g := by
  unfold lock lockIn
  rcases hp : tr.par n with _ | i
  · simp only [lockN, hp]
  · simp only [lockN, hp]
    rw [tr.rank_par n i hp]
    rfl

theorem lockIn_child {n c : Nd} (h : tr.par c = some n) : lockIn tr kap δ g c = lock tr kap δ g n := by
  unfold lockIn; rw [h]

/-- With nothing granted nothing is locked. -/
theorem lock_zero (n : Nd) : lock tr kap δ 0 n = 0 := by
  refine Tree.induction tr (fun n => lock tr kap δ 0 n = 0) (fun n hn => ?_) (fun n i hn ih => ?_) n
  · rw [lock_eq]; unfold lockIn; rw [hn]; simp
  · rw [lock_eq, lockIn_child hn, ih]; simp

variable (hδ : 0 < δ) (hδ1 : δ < 1) (hg : 0 ≤ g) (hk : ∀ n, kap n = 0 ∨ kap n = 1)

section
include hδ hδ1 hg hk

/-- What is locked is never negative and never more than `g / δ`. -/
theorem lock_mem (n : Nd) : 0 ≤ lock tr kap δ g n ∧ lock tr kap δ g n ≤ g / δ := by
  have hd : 0 < 1 - δ := by linarith
  have e : (1 - δ) * (g / δ) + g = g / δ := by field_simp; ring
  have hq : 0 ≤ g / δ := div_nonneg hg hδ.le
  have hs : ∀ n, 0 ≤ kap n * g ∧ kap n * g ≤ g := fun n => by
    rcases hk n with h | h <;> rw [h] <;> constructor <;> linarith
  refine Tree.induction tr (fun n => 0 ≤ lock tr kap δ g n ∧ lock tr kap δ g n ≤ g / δ)
    (fun n hn => ?_) (fun n i hn ih => ?_) n
  · rw [lock_eq]; unfold lockIn; rw [hn]
    have := mul_nonneg hd.le hq
    constructor <;> linarith [hs n]
  · rw [lock_eq, lockIn_child hn]
    have h1 := mul_nonneg hd.le ih.1
    have h2 := mul_le_mul_of_nonneg_left ih.2 hd.le
    constructor <;> linarith [hs n]

theorem lockIn_nonneg (n : Nd) : 0 ≤ lockIn tr kap δ g n := by
  unfold lockIn
  rcases tr.par n with _ | i
  · exact le_rfl
  · exact (lock_mem hδ hδ1 hg hk i).1

/-- **The lock has a floor (PROVED)**, when financing is open at the first date: `g` worn down over the
closures in a row. -/
theorem lock_ge (hr : ∀ n, tr.par n = none → kap n = 1) (n : Nd) :
    (1 - δ) ^ row tr kap n * g ≤ lock tr kap δ g n := by
  classical
  have hd : 0 < 1 - δ := by linarith
  have hop : ∀ n, kap n = 1 → (1 - δ) ^ row tr kap n * g ≤ lock tr kap δ g n := fun n h => by
    rw [row_eq, ite_eq_left h, lock_eq, h]
    have := mul_nonneg hd.le (lockIn_nonneg hδ hδ1 hg hk (tr := tr) n)
    linarith
  refine Tree.induction tr (fun n => (1 - δ) ^ row tr kap n * g ≤ lock tr kap δ g n)
    (fun n hn => hop n (hr n hn)) (fun n i hn ih => ?_) n
  rcases hk n with h | h
  · rw [row_eq, ite_eq_right (by rw [h]; exact zero_ne_one), lock_eq, lockIn_child hn, h]
    unfold rowBefore; rw [hn]
    have := mul_le_mul_of_nonneg_left ih hd.le
    rw [pow_succ]; linarith
  · exact hop n h

end

include hδ in
/-- **Where financing never closes (PROVED)** the lock at the `t`-th date is `g (1 - (1-δ)^(t+1)) / δ`. It rises
to `g / δ`. This is `CompleteLoopGrant.locked` with every grant equal to `g` and a lock that never ends. -/
theorem lock_open (ho : ∀ n, kap n = 1) (n : Nd) :
    lock tr kap δ g n = g * ((1 - (1 - δ) ^ (tr.rank n + 1)) / δ) := by
  refine Tree.induction tr (fun n => lock tr kap δ g n = g * ((1 - (1 - δ) ^ (tr.rank n + 1)) / δ))
    (fun n hn => ?_) (fun n i hn ih => ?_) n
  · rw [lock_eq, ho]; unfold lockIn; rw [hn, tr.rank_root n hn]; field_simp; ring
  · rw [lock_eq, ho, lockIn_child hn, ih, tr.rank_par n i hn]; field_simp; ring

end Lock

/-! ## One step of the fixed point on a finite tree -/

/-- **What the lock has to meet on a tree.** `s` is minus what is locked, so that the plans of
`CompleteLoopBorrowTree` with the limit `s` are plans that hold at least what is locked. -/
structure LockOK (V : VTree Nd I κ J) (lbar g B : ℝ) (ψ : Nd → ℝ) (s : I → Nd → ℝ) : Prop where
  neg : ∀ j n, s j n ≤ 0
  /-- a date adds at most `g` to what is left of the old lock -/
  step : ∀ j n, -s j n ≤ (1 - V.P.δ) * -bef V.tr s j n + g
  B_nonneg : 0 ≤ B
  sum_le : ∀ n, ∑ j, -s j n ≤ B
  /-- `g` is at most half of the least pay -/
  pay : ∀ j n, 2 * g ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n))

section Held

variable {V : VTree Nd I κ J} {s : I → Nd → ℝ} {lbar M ch MM mm g B : ℝ} {ψ : Nd → ℝ}

theorem LockOK.bef_neg (l : LockOK V lbar g B ψ s) (j : I) (n : Nd) : 0 ≤ -bef V.tr s j n := by
  unfold bef
  rcases V.tr.par n with _ | i
  · simp
  · linarith [l.neg j i]

theorem LockOK.bef_sum (l : LockOK V lbar g B ψ s) (n : Nd) : ∑ j, -bef V.tr s j n ≤ B := by
  unfold bef
  rcases V.tr.par n with _ | i
  · simpa using l.B_nonneg
  · exact l.sum_le i

variable [Fintype Nd]

omit [Fintype Nd] in
/-- **Income after the lock is at least half of the least pay (PROVED).** -/
theorem lock_low (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
    (l : LockOK V lbar g B ψ s) (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n) (j : I) (n : Nd) :
    V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) / 2
      ≤ lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j n := by
  have h1 := mul_le_mul_of_nonneg_right (ret_mem h hz hmm hm n).1 (l.bef_neg j n)
  have h2 := l.pay j n
  have h3 := l.step j n
  have h4 : _ ≤ (nums V (hold ψ M) z).2 j n :=
    mul_le_mul_of_nonneg_left (wage_low h hz n) (lab_nonneg h j n)
  unfold lift
  linarith

omit [Fintype Nd] in
/-- **The numbers counted from the lock stay in one range (PROVED).** -/
theorem numsK_mem (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
    (l : LockOK V lbar g B ψ s) (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) {ybar : ℝ}
    (hy : ∀ j n, ybar ≤ V.lab j n
      * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) / 2) :
    ((nums V (hold ψ M) z).1, lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2)
      ∈ Num Nd I ybar (RbV V mm M) (YbV V M + RbV V mm M * B) := by
  have hr := fun n => ret_mem h hz hmm hm n
  have hr0 := fun n => (sub_nonneg.mpr h.reg.δ_le_one).trans (hr n).1
  refine ⟨fun n => ⟨hr0 n, (hr n).2⟩, fun j n => (hy j n).trans (lock_low h hz l hmm hm j n),
    fun n => ?_⟩
  have h1 : ∑ j, (nums V (hold ψ M) z).2 j n ≤ YbV V M :=
    (nums_mem (ybar := 0) h hmm hm (fun j n => mul_nonneg (lab_nonneg h j n) (low_pos h n).le)
      hz).2.2 n
  have h2 : ∑ j, s j n ≤ 0 := sum_nonpos fun j _ => l.neg j n
  have h3 := mul_le_mul_of_nonneg_left (l.bef_sum n) (hr0 n)
  have h4 := mul_le_mul_of_nonneg_right (hr n).2 l.B_nonneg
  show ∑ j, (_ - _ + _) ≤ _
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_neg_distrib] at h3
  linarith

/-- **An equilibrium with the lock under the reading (PROVED)**, on a finite tree. The proof is the one of
`CompleteLoopBorrowTree.heldL_workers` with the facts of a lock in place of those of a loan. -/
theorem held_lock (h : VHypT V lbar M ch ψ) (hℓ : ∀ j, 0 < V.ℓ j) (l : LockOK V lbar g B ψ s)
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) :
    ∃ z a, z ∈ ZBox V (claimTopL V mm M (RbV V mm M * B) + B) ch ∧ HeldL V s (hold ψ M) z a := by
  classical
  obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := house_lift h hℓ
  have hRb := RbV_nonneg h hmm
  set us := RbV V mm M * B with hus
  have hYb : 0 ≤ YbV V M + us := add_nonneg (YbV_nonneg h) (mul_nonneg hRb l.B_nonneg)
  set MM := claimTopL V mm M us + B with hMM
  set nl : Plan Nd → (Nd → ℝ) × (I → Nd → ℝ) := fun z =>
    ((nums V (hold ψ M) z).1, lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2) with hnl
  have hnum : ∀ {z}, z ∈ ZBox V MM ch → nl z ∈ Num Nd I ybar _ _ := fun hz =>
    numsK_mem h hz l hmm hm hy
  have hr : ∀ n, ContinuousOn (fun z => (nums V (hold ψ M) z).1 n) (ZBox V MM ch) := fun n =>
    continuousOn_pi.mp (nums_cont h).fst n
  have hyc : ∀ j n, ContinuousOn (fun z => (nums V (hold ψ M) z).2 j n) (ZBox V MM ch) := fun j n =>
    continuousOn_pi.mp (continuousOn_pi.mp (nums_cont h).snd j) n
  have hnlc : ContinuousOn nl (ZBox V MM ch) := (nums_cont h).fst.prodMk
    (continuousOn_pi.mpr fun j => continuousOn_pi.mpr fun n =>
      ((hyc j n).sub ((hr n).mul continuousOn_const)).add continuousOn_const)
  set a : Plan Nd → I → Nd → ℝ := fun z j n => clm H.u_cont (nl z) j n - s j n with hadef
  have hap : ∀ z j, (fun n => a z j n + s j n) = clm H.u_cont (nl z) j := fun z j => by
    funext n; simp only [hadef, sub_add_cancel]
  have ha : ∀ j n, ContinuousOn (fun z => a z j n) (ZBox V MM ch) := fun j n =>
    ((clm_cont H hRb hYb j n).comp hnlc fun z hz => hnum hz).sub continuousOn_const
  have hbest : ∀ z ∈ ZBox V MM ch, ∀ j, BestL V s (a z)
      (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j := fun z hz j => by
    unfold BestL
    rw [hap]
    exact clm_bestN H hδ h.kap_open (fun j => one_pos.trans (h.σ_gt_one j))
      (fun j => (h.σ_gt_one j).ne') (fun _ => rfl) (hnum hz) hRb hYb j
  have hpos : ∀ z ∈ ZBox V MM ch, ∀ j n, 0 < cN (frame V fun j => crraUtility (V.σ j))
      (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a z j) n := fun z hz j n =>
    eats_pos (hbest z hz) j n
  have hvc : ∀ n j, ContinuousOn (fun z => vw V (hold ψ M) z (a z) n j) (ZBox V MM ch) := fun n j =>
    continuousOn_const.sup (xN_cont h ha n j)
  have hwc : ∀ n j, ContinuousOn (fun z => (V.rl n).weights (vw V (hold ψ M) z (a z) n) j)
      (ZBox V MM ch) := fun n j =>
    (V.keep.cont h.weights_cont n j).comp_continuousOn (continuousOn_pi.mpr fun i => hvc n i)
  have hcl : ∀ lo hi : ℝ, Continuous (clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  have hc0 : ∀ n, ContinuousOn (fun z => max 0 (∑ j, a z j n)) (ZBox V MM ch) := fun n =>
    continuousOn_const.sup (continuousOn_finsetSum _ fun j _ => ha j n)
  have hstep : ∀ N n i, ContinuousOn (fun z => stepL V (hold ψ M) a N z n i) (ZBox V MM ch) := by
    intro N n i
    fin_cases i
    · exact hc0 n
    · exact capOut_cont h n
    · exact (hcl _ _).comp_continuousOn ((zc n 2).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dSplit_cont h ha hpos n j))))
    · exact (hcl _ _).comp_continuousOn ((zc n 3).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (dInv_cont h ha hpos n j))))
  have hMM0 : 0 ≤ MM := add_nonneg (add_nonneg H.K0_nonneg
    (sum_nonneg fun n _ => Btop_nonneg hRb hYb H.K0_nonneg _)) l.B_nonneg
  have hmaps : ∀ N, ∀ z ∈ ZBox V MM ch, stepL V (hold ψ M) a N z ∈ ZBox V MM ch := by
    intro N z hz n
    refine ⟨⟨le_max_left _ _, max_le hMM0 ?_⟩, capOut_mem h hz n,
      clamp_mem (V.keep.lo_le h.tlo_le n) _, clamp_mem zero_le_one _⟩
    have h1 : ∑ j, clm H.u_cont (nl z) j n ≤ claimTopL V mm M us := clm_sum_le H (hnum hz) hRb hYb n
    have h2 := l.sum_le n
    simp only [hadef, sum_sub_distrib, sum_neg_distrib] at h2 ⊢
    linarith
  have hcomp : IsCompact (ZBox V MM ch) := by
    rw [zbox_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ (ZBox V MM ch) := by
    rw [zbox_eq]; exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hne : (ZBox V MM ch).Nonempty := ⟨fun n => ![0, V.cl n, V.lo n, 0], fun n =>
    ⟨⟨le_rfl, hMM0⟩, ⟨le_rfl, h.cl_le n⟩, ⟨le_rfl, V.keep.lo_le h.tlo_le n⟩, le_rfl, zero_le_one⟩⟩
  have hfix : ∀ N, ∃ z ∈ ZBox V MM ch, stepL V (hold ψ M) a N z = z := by
    intro N
    obtain ⟨x, hx⟩ := FixedPointToolkit.brouwer_interface (ZBox V MM ch) hconv hcomp hne
      ⟨fun z => ⟨stepL V (hold ψ M) a N z, hmaps N z z.2⟩,
        ((continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_pi.mpr fun n => continuousOn_pi.mpr fun i => hstep N n i))).subtype_mk _⟩
    exact ⟨x, x.2, congrArg Subtype.val hx⟩
  choose w hw hwf using hfix
  obtain ⟨z, hz, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hw
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun n => f (w (φ n))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => hw _⟩)
  have pass : ∀ (n : Nd) (i : Fin 4) {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      (∀ N, w N n i = f (w N)) → z n i = f z := fun n i f hf he =>
    tendsto_nhds_unique (lim (zc n i)) ((lim hf).congr fun N => (he (φ N)).symm)
  have e0 : ∀ n, z n 0 = max 0 (∑ j, a z j n) := fun n =>
    pass n 0 (hc0 n) fun N => (congrFun (congrFun (hwf N) n) 0).symm
  have e1 : ∀ n, z n 1 = capOut V (hold ψ M) z n := fun n =>
    pass n 1 (capOut_cont h n) fun N => (congrFun (congrFun (hwf N) n) 1).symm
  have hsp := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n)
      (V.keep.lo_le h.tlo_le n)
      (lim (zc n 2)) (hz n).2.2.1 (x := fun N => vw V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => le_max_left _ _) (fun j => le_max_left _ _) (fun j => lim (hwc n j))
      (d := fun N j => dSplit V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
      (d0 := dSplit V (hold ψ M) z (a z) n) (fun j => lim (dSplit_cont h ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 2).symm) (G := G)
  have hin := fun n G => slopes_limit (N := φ) hφ.tendsto_atTop (V.rl n) (V.keep.quota h.quota n)
      zero_le_one
      (lim (zc n 3)) (hz n).2.2.2 (x := fun N => vw V (hold ψ M) (w (φ N)) (a (w (φ N))) n)
      (fun N j => le_max_left _ _) (fun j => le_max_left _ _) (fun j => lim (hwc n j))
      (d := fun N j => dInv V (hold ψ M) (w (φ N)) (a (w (φ N))) n j)
      (d0 := dInv V (hold ψ M) z (a z) n) (fun j => lim (dInv_cont h ha hpos n j))
      (Eventually.of_forall fun N => (congrFun (congrFun (hwf (φ N)) n) 3).symm) (G := G)
  exact ⟨z, a z, hz, hbest z hz, e0, e1,
    ⟨fun n G hG => (hsp n G hG).1, fun n G hG => (hsp n G hG).2,
      fun n G hG => (hin n G hG).1, fun n G hG => (hin n G hG).2⟩⟩


end Held

/-! ## Capital keeps its band -/

section Band

variable [Fintype Nd] {V : VTree Nd I κ J} {s : I → Nd → ℝ} {lbar M ch MM mm g B : ℝ}

/-- **Capital stays in one band (PROVED).** The floor is what is locked. The top is where full output only
makes good the wear of capital. -/
theorem lock_band (h : VHypT V lbar M ch fun _ => mm)
    (hMt : V.prod.top M ≤ V.P.δ * M) (l : LockOK V lbar g B (fun _ => mm) s)
    (hfl : ∀ n, Inner V n → mm ≤ ∑ j, -s j n) {z : Plan Nd} {a : I → Nd → ℝ} (hz : z ∈ ZBox V MM ch)
    (hv : HeldL V s (hold (fun _ => mm) M) z a) :
    (∀ n, z n 0 = ∑ j, a j n) ∧ (∀ j n, -s j n ≤ a j n) ∧ (∀ n, Inner V n → mm ≤ z n 0) ∧
      ∀ n, z n 0 ≤ M := by
  have ha : ∀ j n, -s j n ≤ a j n := fun j n => by linarith [((hv.best j).1 n).1]
  have hs := fun n => sum_le_sum fun j (_ : j ∈ univ) => ha j n
  have hcl : ∀ n, z n 0 = ∑ j, a j n := fun n => by
    rw [hv.clear, max_eq_right ((sum_nonneg fun j _ => by linarith [l.neg j n]).trans (hs n))]
  have hlo : ∀ n, Inner V n → mm ≤ z n 0 := fun n hn => by
    rw [hcl]; exact (hfl n hn).trans (hs n)
  have hd : 0 ≤ 1 - V.P.δ := sub_nonneg.2 h.reg.δ_le_one
  -- one node, when what is brought in is capital as it is read
  have step : ∀ n, ∑ j, ain (fr V) j (a j) n = kN V (hold (fun _ => mm) M) z n → z n 0 ≤ M :=
    fun n hK => by
    have hpos : ∀ j, 0 < cN (fr V) (nums V (hold (fun _ => mm) M) z).1
        (nums V (hold (fun _ => mm) M) z).2 j (a j) n := fun j => eats_pos hv.best j n
    have h1 := sum_nonneg fun j (_ : j ∈ univ) => (hpos j).le
    have hKp := kN_pos h z n
    have hKM := (kN_mem h z n).2
    have hY := yN_pos h hz n
    have e : ∑ j, cN (fr V) (nums V (hold (fun _ => mm) M) z).1
        (nums V (hold (fun _ => mm) M) z).2 j (a j) n
        = capI V (hold (fun _ => mm) M) z n + wgN V (hold (fun _ => mm) M) z n - z n 0 := by
      unfold cN
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hK, ← hcl]
      show capI V _ z n / kN V _ z n * kN V _ z n + ∑ j, V.lab j n * wgN V _ z n - _ = _
      rw [div_mul_cancel₀ _ hKp.ne', ← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
    rw [e] at h1
    have h5 := (spN_bounds h hz n (hz n).2.2.2).1
    have h6 := (rnN_bounds h hz n).2
    have h7 := mul_nonneg (h.lam_nonneg n) hY.le
    have h8 := mul_le_mul_of_nonneg_right h.mreg.shares hY.le
    have h9 := (h.mreg.Y_le_top (cap_pos h hz n) hKp).trans (h.mreg.top_mono hKp hKM)
    have h10 := mul_le_mul_of_nonneg_left hKM hd
    unfold capI wgN iN at h1
    unfold yN at h6 h7 h8 h1
    linarith
  refine ⟨hcl, ha, hlo, Tree.induction V.tr _ (fun n hn => step n ?_) fun n i hn ih => step n ?_⟩
  · unfold ain kN
    show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some i => a j i) = _
    rw [hn]
    show ∑ j, V.x0 j * V.P.K0 = V.P.K0
    rw [← sum_mul, h.x0_sum, one_mul]
  · unfold kN
    show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some i => a j i) = _
    rw [hn]
    show ∑ j, a j i = hold _ M i (z i 0)
    rw [← hcl]
    unfold hold
    rw [min_eq_left ih, max_eq_right (hlo i ⟨n, hn⟩)]

end Band

/-- The numbers don't change when capital stays in the band. -/
theorem nums_plain [Fintype Nd] {V : VTree Nd I κ J} {ψ : Nd → ℝ} {M : ℝ} {z : Plan Nd}
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) :
    nums V (hold ψ M) z = nums V plain z ∧ capOut V (hold ψ M) z = capOut V plain z := by
  have hk := kN_plain hr
  have hs := spN_plain hr
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [hs]
  have hy : yN V (hold ψ M) z = yN V plain z := by funext n; unfold yN; rw [hk]
  have hrn : rnN V (hold ψ M) z = rnN V plain z := by funext n; unfold rnN; rw [hk]
  have hc : capI V (hold ψ M) z = capI V plain z := by
    funext n; unfold capI; rw [hk, hi, hy, hrn]
  have hw : wgN V (hold ψ M) z = wgN V plain z := by funext n; unfold wgN; rw [hy]
  exact ⟨by unfold nums; rw [hk, hc, hw], by funext n; unfold capOut; rw [hi]⟩

/-! ## No last date -/

section Limit

variable {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S] {W : VInf S I κ J} {m0 M cT ch : ℝ}
  {zT : ∀ T, Plan (Hist S T)} {aT : ∀ T, I → Hist S T → ℝ} {φ : ℕ → ℕ} {z : Plan (IHist S)}
  {a : I → IHist S → ℝ}

/-- **From the cuts to no last date (PROVED).** The proof of `CompleteLoopBorrowForever.loans_limit`, for any
limits `s` of either sign, when claims stay within one bound. -/
theorem lims_limit [Nonempty I] {lbar R wl A : ℝ} {k : ℕ} {s : I → IHist S → ℝ}
    (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k) (hj : ∀ j, 0 < W.ℓ j) (hm0 : 0 < m0)
    (hmM : m0 ≤ M) (hwl : 0 < wl) (hA0 : 0 ≤ A)
    (hyp : ∀ T, VHypT (W.cut T cT) lbar M ch (fun _ => m0))
    (hbT : ∀ T j, BestL (W.cut T cT) (cutS s T) (aT T) (nums (W.cut T cT) plain (zT T)).1
      (nums (W.cut T cT) plain (zT T)).2 j)
    (hclT : ∀ T n, zT T n 0 = ∑ j, aT T j n)
    (hbuT : ∀ T n, zT T n 1 = capOut (W.cut T cT) plain (zT T) n)
    (haT : ∀ T j (m : Hist S T), m.1.val < T → aT T j m ∈ Set.Icc (-A) A)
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
  have hlq := W.keep.lq_pos
  have hmem : ∀ T (m : Hist S T), m.1.val < T → ∀ i, zT T m i ∈
      Set.Icc (W.zlo m0 cT (emb T m) i) (W.zhi M ch (emb T m) i) := fun T m hm i => by
    have h1 := hbd T m (inner_cut hm)
    obtain ⟨MM, h2⟩ := hbox T
    fin_cases i
    · exact h1
    · exact (h2 m).2.1
    · exact (h2 m).2.2.1
    · exact (h2 m).2.2.2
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
    refine Eq.trans ?_ (((hAg q (cutN (φ q) n hq.le) hq).here 0).trans (hclT _ _)).symm
    exact sum_congr rfl fun j _ => ext_cut _ hq.le
  have hbuild : ∀ n, z n 1 = capOut (W.full cT) plain z n := fun n => by
    have hco := ((capOut_cont (MM := M) hfull n).continuousWithinAt hzB).tendsto.comp hzw
    rw [hcp] at hco
    refine tendsto_nhds_unique (hzc n 1) (hco.congr' ?_)
    filter_upwards [hev n] with q hq
    refine Eq.trans ?_ (((hAg q (cutN (φ q) n hq.le) hq).here 1).trans (hbuT _ _)).symm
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
      (fun e => mul_pos (mul_pos hlq e) hwl) hy0 (Or.inl (hj j))
    exact CompleteLoopTreeCatch.catch_limit (E := W.house cT) (j := j) (σ := W.σ j) rfl
      (hb.σ_gt_one j) (hπ j)
      (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) (sub_nonneg.mpr hb.reg.δ_le_one) hφ
      (rT := fun T => (nums (W.cut T cT) plain (zT T)).1)
      (yT := fun T => lift (histTree S T) (cutS s T) (nums (W.cut T cT) plain (zT T)).1
        (nums (W.cut T cT) plain (zT T)).2)
      (aT := fun T n => aT T j n + cutS s T j n)
      (fun T n => (sub_nonneg.mpr hb.reg.δ_le_one).trans (hnb T n).1.1)
      (fun T n => hy0.trans ((hnb T n).2 j))
      (fun T => hbT T j) (r := W.r cT z)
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
/-! ## Nobody gains from another vote -/

section Votes

variable {S : Type u} [Fintype S] {W : VInf S I κ J} {c : ℝ} {sl : I → IHist S → ℝ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **No investment share beats the one in force (PROVED)**, when nobody owes anything. The claims that
are locked count in the vote. -/
theorem invest_unbeaten_lock [Nonempty S] {lbar M ch m0 : ℝ} (hA : AllocF W sl c z a)
    (hs : SlopesF W c z a) (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hm0 : 0 < m0)
    (hmK : m0 ≤ W.P.K0) (ha0 : ∀ j n, 0 ≤ a j n) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) :
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesF W sl c z a n (yInv (W.full c) plain z a n θ) := by
  classical
  have hl : LoanOK (W.full c) lbar M m0 4 (fun _ => m0) fun _ _ => 0 :=
    { nonneg := fun _ _ => le_rfl
      carry := fun j n => by
        have e : bef (W.full c).tr (fun (_ : I) _ => (0 : ℝ)) j n = 0 := by
          unfold bef; rcases (W.full c).tr.par n with _ | i <;> rfl
        rw [e, mul_zero, mul_zero]
        exact mul_nonneg (lab_nonneg hfull j n) (low_pos hfull n).le }
  have howe : ∀ j n, -bef (W.full c).tr (fun (_ : I) _ => (0 : ℝ)) j n
      ≤ ain (fr (W.full c)) j (a j) n := fun j n => by
    have e : bef (W.full c).tr (fun (_ : I) _ => (0 : ℝ)) j n = 0 := by
      unfold bef; rcases (W.full c).tr.par n with _ | i <;> rfl
    rw [e, neg_zero]
    unfold ain
    rcases (fr (W.full c)).tr.par n with _ | m
    · exact mul_nonneg (hfull.x0_nonneg j) hfull.reg.K0_pos.le
    · exact ha0 j m
  rintro n θ hθ ⟨G, hG, hgain⟩
  refine invest_no_move_at (m := mu (W.full c) plain z a)
    (fun j k => mul_pos (mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
      (Real.rpow_pos_of_pos (hA.pos j k) _)) hA.build howe hs.invest_up hs.invest_down hfull hl hm0 hmK
      hzB hband n θ hθ G hG fun i hi =>
    gainF_pos hA hfull.σ_gt_one (fun j k => mul_pos (pow_pos (hfull.reg.β_pos j) _) (hfull.pr_pos k))
      hfull.kap_open (fun k hk => ?_) (hgain i hi)
  unfold yInv VInf.y
  rw [ite_eq_right fun e => by rw [e] at hk; omega,
    ite_eq_right (show ¬ (W.full c).tr.par k = some n from fun e => by
      have : k.1 = n.1 + 1 := (itree S).rank_par k n e
      omega)]
  ring

end Votes

/-! ## The numbers a lock needs -/

/-- The floor under capital that a lock of `g` a date gives, with at most `k` closures in a row. -/
noncomputable def floorK (D : VData I κ J) (k : ℕ) (g : ℝ) : ℝ :=
  Fintype.card I * ((1 - D.P.δ) ^ k * g)

/-- **When a lock of `g` a date fits an economy.** `c` is the floor of compute, `M` the top of capital and
`ℓ0` the least part of pay that a household gets. -/
structure LockFit (D : VData I κ J) (lbar ℓ0 : ℝ) (k : ℕ) (g c M : ℝ) : Prop where
  g_pos : 0 < g
  floor_le : floorK D k g ≤ D.P.K0
  K0_le : D.P.K0 ≤ M
  /-- at `M` full output only makes good the wear of capital -/
  top_le : D.prod.top M ≤ D.P.δ * M
  c_pos : 0 < c
  c_le : c ≤ capTot D.P
  c_dem : c ≤ D.prod.D (floorK D k g)
  rent : ∀ C K, c ≤ C → floorK D k g ≤ K → D.bc * (c - (1 - D.dc) * C) ≤ D.prod.rn C K
  ℓ0_pos : 0 < ℓ0
  /-- `g` is at most half of the least pay -/
  pay : 2 * g ≤ ℓ0 * ((D.prod.ω - (1 - D.tlo) * lbar) * D.prod.Y c (floorK D k g))

section Fit

variable {D : VData I κ J} {lbar ℓ0 : ℝ}

/-- **Every small lock fits (PROVED).** Output for each unit of capital has no bound when capital is small.
So the pay at the floor falls more slowly than the floor, also where the floor of compute falls with it. -/
theorem lock_fits [Nonempty I] (b : VoteBase D lbar) (h0 : 0 < ℓ0) (k : ℕ) :
    ∃ M g1, 0 < g1 ∧ ∀ g, 0 < g → g ≤ g1 → ∃ c, LockFit D lbar ℓ0 k g c M := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hK0 := b.reg.K0_pos
  have hD0 := b.mreg.D_pos hK0
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ := CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  have hw : 0 < D.prod.ω - (1 - D.tlo) * lbar := by linarith [b.wage_ok]
  set e := Fintype.card I * (1 - D.P.δ) ^ k with he
  have he0 : 0 < e := mul_pos hN (pow_pos hd k)
  have hfl : ∀ g, floorK D k g = e * g := fun g => by unfold floorK; rw [he]; ring
  set η := (q * 1) ^ D.prod.g with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos (by linarith) _
  set R := 2 / (ℓ0 * ((D.prod.ω - (1 - D.tlo) * lbar) * η) * e) with hR
  have hden : 0 < ℓ0 * ((D.prod.ω - (1 - D.tlo) * lbar) * η) * e := by positivity
  obtain ⟨ρ, hρ, hρt⟩ : ∃ ρ > 0, ∀ x, 0 < x → x ≤ ρ → R ≤ D.prod.top x / x := by
    have h3 := b.top.zero.eventually_ge_atTop R
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
    obtain ⟨r, hr, h4⟩ := h3
    refine ⟨r / 2, half_pos hr, fun x hx hxr => h4 ?_ hx⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hx]; linarith
  obtain ⟨M, hM1, hM2⟩ := ((b.top.inf.eventually (gt_mem_nhds b.δ_pos)).and
    (eventually_ge_atTop D.P.K0)).exists
  have hMp := hK0.trans_le hM2
  refine ⟨M, min ρ D.P.K0 / e, div_pos (lt_min hρ hK0) he0, fun g hg hgg => ?_⟩
  have hx : e * g ≤ min ρ D.P.K0 := by rw [le_div_iff₀ he0] at hgg; linarith
  have hx0 : 0 < e * g := mul_pos he0 hg
  have hDm := b.mreg.D_pos hx0
  obtain ⟨hcD, hrent⟩ := hq (e * g) hx0 (q * D.prod.D (e * g)) (mul_pos hq0 hDm)
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le)
  refine ⟨q * D.prod.D (e * g),
    { g_pos := hg
      floor_le := by rw [hfl]; exact hx.trans (min_le_right _ _)
      K0_le := hM2
      top_le := ((div_lt_iff₀ hMp).1 hM1).le
      c_pos := mul_pos hq0 hDm
      c_le := ?_
      c_dem := by rw [hfl]; exact hcD
      rent := by rw [hfl]; exact hrent
      ℓ0_pos := h0
      pay := ?_ }⟩
  · have h6 := mul_le_mul_of_nonneg_left (b.mreg.D_mono hx0 (hx.trans (min_le_right _ _))) hq0.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  · rw [hfl]
    have h3 := least_output b.mreg b.top hx0 le_rfl le_rfl hq0 hq1 one_pos le_rfl
      (C := q * D.prod.D (e * g)) (by rw [one_mul])
    have h4 := hρt _ hx0 (hx.trans (min_le_left _ _))
    rw [le_div_iff₀ hx0, hR, div_mul_eq_mul_div, div_le_iff₀ hden] at h4
    have h5 : 2 * g ≤ D.prod.top (e * g) * (ℓ0 * ((D.prod.ω - (1 - D.tlo) * lbar) * η)) :=
      le_of_mul_le_mul_right (by linarith) he0
    have h6 := mul_le_mul_of_nonneg_left h3 (mul_pos h0 hw).le
    linarith

end Fit

/-! ## The equilibrium with a lock -/

section Loop

variable {S : Type u} [Fintype S]

/-- Minus what is locked, as a limit in the sense of `CompleteLoopBorrowForever`. -/
noncomputable def held (W : VInf S I κ J) (g : ℝ) (_ : I) (n : IHist S) : ℝ :=
  -lock (itree S) W.kap W.P.δ g n

/-- **A vote equilibrium in which every household holds at least what is locked, with no last date.**
Everything else is the core. `held_limits` says what the limits are. -/
def LockEq (W : VInf S I κ J) (g c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop :=
  VoteEqF W (held W g) c z a

/-- **With nothing locked this is the core (PROVED).** -/
theorem lockEq_zero {W : VInf S I κ J} {c : ℝ} {z : Plan (IHist S)}
    {a : I → IHist S → ℝ} (hP : 0 < W.P.K0) (hx : ∀ j, 0 ≤ W.x0 j)
    (hk : ∀ n, 0 < kN (W.full c) plain z n) : LockEq W 0 c z a ↔ W.VoteEq c z a := by
  have e : held W 0 = fun _ _ => 0 := by funext j n; unfold held; rw [lock_zero, neg_zero]
  unfold LockEq; rw [e]; exact zero_is_core_inf hP hx hk

omit [Fintype S] in
theorem bef_held (W : VInf S I κ J) (g : ℝ) (j : I) (n : IHist S) :
    bef (itree S) (held W g) j n = -lockIn (itree S) W.kap W.P.δ g n := by
  unfold bef lockIn held
  rcases (itree S).par n with _ | i <;> simp

/-- **What a plan may be (PROVED).** At every node a household holds at least what is locked. While
financing is shut it holds at most what is left of all it brought in. -/
theorem held_limits {W : VInf S I κ J} {g c : ℝ} {j : I} {b : IHist S → ℝ} :
    Limits (W.house c) j (fun n => b n + held W g j n) ↔
      ∀ n, lock (itree S) W.kap W.P.δ g n ≤ b n ∧
        (W.kap n = 0 → b n ≤ (1 - W.P.δ) * ain (W.house c) j b n) := by
  refine forall_congr' fun n => and_congr ?_ (forall_congr' fun h0 => ?_)
  · unfold held; constructor <;> intro h <;> linarith
  · have e := ain_lift (T := W.house c) (a := fun _ => b) (s := held W g) j n
    rw [e]
    show b n + held W g j n ≤ (1 - W.P.δ) * (_ + bef (itree S) (held W g) j n) ↔ _
    have h0 : W.kap n = 0 := h0
    have h1 := lock_eq (tr := itree S) (kap := W.kap) (δ := W.P.δ) (g := g) n
    rw [h0] at h1
    rw [bef_held]; unfold held
    constructor <;> intro h <;> linarith

variable [DecidableEq S] [Nonempty S]

/-- **A vote equilibrium with claims that can't be sold (PROVED).** No last date, any finite set of shocks,
at most `k` closures in a row and financing open at the first date. Everybody foresees the lock. -/
theorem lock_loop [Nonempty I] {W : VInf S I κ J} {lbar ℓ0 g c M : ℝ} {k : ℕ}
    (hb : VoteBase W.toVData lbar) (h : InfOK W lbar k)
    (hopen : ∀ n, (itree S).par n = none → W.kap n = 1) (hℓ : ∀ j, ℓ0 ≤ W.lq * W.ℓ j)
    (f : LockFit W.toVData lbar ℓ0 k g c M) :
    ∃ (ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), LockEq W g c z a ∧
      (∀ n, floorK W.toVData k g ≤ z n 0 ∧ z n 0 ≤ M) ∧ z ∈ ZBox (W.full c) M ch ∧
      VHypT (W.full c) lbar M ch (fun _ => floorK W.toVData k g) := by
  have hd : 0 < 1 - W.P.δ := by linarith [hb.δ_lt_one]
  have hN : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hg := f.g_pos
  set m0 := floorK W.toVData k g with hm0d
  have hm0 : 0 < m0 := mul_pos hN (mul_pos (pow_pos hd k) hg)
  have hmem := lock_mem (tr := itree S) hb.δ_pos hb.δ_lt_one hg.le h.open_or
  have hle : ∀ n, (1 - W.P.δ) ^ k * g ≤ lock (itree S) W.kap W.P.δ g n := fun n =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hd.le (by linarith [hb.δ_pos]) (h.rows n)) hg.le).trans
      (lock_ge hb.δ_pos hb.δ_lt_one hg.le h.open_or hopen n)
  have hℓp : ∀ j, 0 < W.ℓ j := fun j =>
    pos_of_mul_pos_right (f.ℓ0_pos.trans_le (hℓ j)) W.keep.lq_pos.le
  set ch := max (capTot W.P) (W.prod.D M) with hch
  have hyp : ∀ T, VHypT (W.cut T c) lbar M ch (fun _ => m0) := fun T =>
    hyp_of_base (V := W.cut T c) hb (cut_ok h T c) rfl hm0 f.floor_le f.K0_le f.c_pos f.c_le
      (le_max_left _ _) (le_max_right _ _) f.c_dem f.rent
  have hw : 0 < W.prod.ω - (1 - W.tlo) * lbar := by linarith [hb.wage_ok]
  set Y0 := (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c m0 with hY0
  have hY0p : 0 < Y0 := mul_pos hw (hb.mreg.Y_pos f.c_pos hm0)
  have hkF : ∀ T n, m0 ≤ kFl (W.cut T c) (fun _ => m0) n := fun T n => by
    unfold kFl
    rcases (W.cut T c).tr.par n with _ | i
    · exact f.floor_le
    · exact le_rfl
  have hcF : ∀ T n, c ≤ cFl (W.cut T c) n := fun T n => by
    unfold cFl
    rcases (W.cut T c).tr.par n with _ | i
    · exact f.c_le
    · exact le_rfl
  have hlow : ∀ T j n, W.lq * W.ℓ j * Y0 ≤ (W.cut T c).lab j n * (((W.cut T c).prod.ω
      - (1 - (W.cut T c).tlo) * lbar) * (W.cut T c).prod.Y (cFl (W.cut T c) n)
        (kFl (W.cut T c) (fun _ => m0) n)) := fun T j n =>
    mul_le_mul ((W.cut T c).keep.lab_low j n) (mul_le_mul_of_nonneg_left
      (hb.mreg.Y_mono f.c_pos (hcF T n) hm0 (hkF T n)) hw.le) hY0p.le (lab_nonneg (hyp T) j n)
  have hin : ∀ T (n : Hist S T), Inner (W.cut T c) n → n.1.val < T := fun T n ⟨m, hm⟩ => by
    have hr : m.1.val = n.1.val + 1 := (histTree S T).rank_par _ _ hm
    have := m.1.isLt; omega
  have hlk : ∀ T, LockOK (W.cut T c) lbar g (Fintype.card I * (g / W.P.δ)) (fun _ => m0)
      (cutS (held W g) T) := fun T =>
    { neg := fun j n => by
        unfold cutS held; split_ifs
        · linarith [(hmem (emb T n)).1]
        · exact le_rfl
      step := fun j n => by
        rw [show bef (W.cut T c).tr (cutS (held W g) T) j n = bef (itree S) (held W g) j (emb T n)
          from bef_cut T j n, bef_held, neg_neg]
        have h1 := lock_eq (tr := itree S) (kap := W.kap) (δ := W.P.δ) (g := g) (emb T n)
        have h2 := mul_nonneg hd.le (lockIn_nonneg (tr := itree S) hb.δ_pos hb.δ_lt_one hg.le
          h.open_or (emb T n))
        show _ ≤ (1 - W.P.δ) * _ + g
        unfold cutS held; split_ifs
        · rw [neg_neg, h1]
          rcases h.open_or (emb T n) with e | e <;> rw [e] <;> linarith
        · linarith
      B_nonneg := by have := hb.δ_pos; positivity
      sum_le := fun n => by
        rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
        refine sum_le_sum fun j _ => ?_
        unfold cutS held; split_ifs
        · rw [neg_neg]; exact (hmem (emb T n)).2
        · rw [neg_zero]; exact div_nonneg hg.le hb.δ_pos.le
      pay := fun j n => (f.pay.trans (mul_le_mul_of_nonneg_right (hℓ j) hY0p.le)).trans (hlow T j n) }
  have hfl : ∀ T n, Inner (W.cut T c) n → m0 ≤ ∑ j, -cutS (held W g) T j n := fun T n hn => by
    rw [hm0d, floorK, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun j _ => ?_
    rw [cutS_in (hin T n hn)]; unfold held; rw [neg_neg]; exact hle _
  choose zT aT hzT hvT using fun T => held_lock (hyp T) hℓp (hlk T) hm0 (hkF T)
  have hbnd := fun T => lock_band (hyp T) f.top_le (hlk T) (hfl T) (hzT T) (hvT T)
  have hr : ∀ T n, Inner (W.cut T c) n → m0 ≤ zT T n 0 ∧ zT T n 0 ≤ M := fun T n hn =>
    ⟨(hbnd T).2.2.1 n hn, (hbnd T).2.2.2 n⟩
  have hnp := fun T => nums_plain (hr T)
  have ha0 : ∀ T j n, 0 ≤ aT T j n := fun T j n => by
    linarith [(hbnd T).2.1 j n, (hlk T).neg j n]
  have hM0 : 0 ≤ M := (hb.reg.K0_pos.trans_le f.K0_le).le
  have hmM : m0 ≤ M := f.floor_le.trans f.K0_le
  obtain ⟨z, a, hA, hS, hband, hzB, hfull⟩ := lims_limit (s := held W g) (R := RbV (W.cut 0 c) m0 M)
    (wl := Y0 / 2) hb h hℓp hm0 hmM (half_pos hY0p) hM0 hyp
    (fun T j => by rw [← (hnp T).1]; exact (hvT T).best j) (fun T => (hbnd T).1)
    (fun T n => by rw [← (hnp T).2]; exact (hvT T).build n)
    (fun T j m _ => ⟨by linarith [ha0 T j m], by
      have h1 := single_le_sum (f := fun i => aT T i m) (fun i _ => ha0 T i m) (mem_univ j)
      rw [← (hbnd T).1] at h1
      exact h1.trans ((hbnd T).2.2.2 m)⟩)
    (fun T => (voteEqL_hold_iff (s := fun _ _ => 0) (hr T)).2.1 (hvT T).slopes) hr (fun T => ⟨_, hzT T⟩)
    (fun T n => by
      rw [← (hnp T).1]
      refine ⟨ret_mem (hyp T) (hzT T) hm0 (hkF T) n, fun j => ?_⟩
      have h1 := lock_low (hyp T) (hzT T) (hlk T) hm0 (hkF T) j n
      have h2 := hlow T j n
      refine le_trans ?_ h1
      linarith)
  have hpos : ∀ j n, 0 ≤ a j n := fun j n => (hmem n).1.trans ((held_limits.1 (hA.limits j)) n).1
  exact ⟨ch, z, a, { toAllocF := hA
                     split_unbeaten := split_unbeatenF hA hS hfull hzB hband
                     invest_unbeaten := invest_unbeaten_lock hA hS hfull hm0 f.floor_le hpos hzB hband },
    hband, hzB, hfull⟩

end Loop


end CompleteLoopLock
