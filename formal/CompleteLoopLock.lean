/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowForever
import CompleteLoopBorrowLimit
import CompleteLoopGrant
import CompleteLoopHoursNoRule

/-!
# An equal grant of which a part can't be sold, in one equilibrium

`CompleteLoopGrant` shows that a grant which may be sold gives ownership no floor: the less patient eat it.
It also says what a lock would give along one path, with no equilibrium. Here the lock is in the equilibrium.

**The rule.** Out of the grant of each date with open financing every household has to keep claims worth `g`
for good. The rest of the grant it may sell. What is locked wears down as capital does. While financing is
shut nothing is added. So the lock follows `lock' = (1 - δ) lock + g` or `lock' = (1 - δ) lock`, from zero at
the start. It depends on when financing was open and on nothing else. No vote moves it, and everybody
foresees it.

Everything else is the core with the grant. Locked claims earn what every claim earns, are part of capital
and count in votes. A household may hold more than the lock and never less (`held_limits`). In the terms of the
files on small loans this is a limit below zero, so their definitions of plans and votes are used as
they stand.

## PROVED

- `lock_eq`, `lock_mem`, `lock_ge`, `lock_open`, `lock_is_locked`: the law of the lock, its bounds, and that with
  financing always open it is `CompleteLoopGrant.locked` with a lock that never ends.
- `lock_loop`: a vote equilibrium with no last date and the lock foreseen, for any finite set of shocks.
  The floor under capital is what is locked.
- `lock_fits`: every small enough `g` fits every economy of the core in which everybody has pay. Pay at the
  floor falls more slowly than the floor, also where the floor under compute falls with it.
- `locked_grant`: the two together for the economy with an equal grant, from primitives. A household may have
  neither work nor claims at the start.
- `grant_covers`: at every node a household's grant, after its part of the levy, is at least twice `g`. So the lock is paid
  by the grant and is never an order to buy with wages.
- `owns_for_good`, `owns_open`: everybody's part of all claims has a floor, `(1-δ)^i g / M` when `i` closures
  came in a row, and `(g / δ) / M` in the long run where financing never closes.
- `lock_witness`: one yearly economy, twice. With the whole grant free to sell the household that
  never works holds nothing at dates that never stop coming. With a small part locked nobody ever falls below a
  floor again. These are two equilibria that exist, one for each rule.

## NEGATIVE

- `lock_no_gain`, `lock_costs`: at given returns and incomes the lock never makes a household better off. It is a loss, by one
  amount above zero, for a household that would hold less somewhere.
- `back_to_lock`: in a certain future with financing always open, a household less patient than another of the
  same curvature comes back to exactly what is locked, at dates that never stop coming. The lock sets what it
  owns. Its own saving doesn't.

## Limits

- Given an equilibrium, the floor on ownership is the lock itself divided by the most that capital can be. What is new is
  that an equilibrium with votes and no last date has the lock in it.
- `g` is given and small. `lock_fits` gives a bound for it and not the largest one. In the
  example the lock is about one part in eighty of a household's first grant (`g` is 1/256, and by hand the
  grant is about 0.31 at the start), and the floor it gives is one part in 100,000 of all claims. The floor goes to zero with `g`.
- A lock on the whole grant is **OPEN**. The lock would then move with output and so with votes.
- Everybody's lock is the same. Nobody is born and nobody dies.
- Financing has to be open at the first date. Else nothing is locked until it opens.
- Nobody may borrow against locked claims. With small loans people could undo a part of the lock: **OPEN**.
- `lock_costs` holds returns fixed. Whether people are better off once returns have moved is **OPEN**.
- `back_to_lock` needs a certain future. `CompleteLoopRiskRunsOut.back_to_lock_risk` has it with real risk.
- The grant is a given part of output, and nobody votes on it or on the lock.
- The example keeps `topUp`, the part of claims' earnings that may pay for compute, at zero. The theorems hold for any value
  that the core allows.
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

include hδ in
/-- The lock is the one of `CompleteLoopGrant.locked` when every grant locks `g` and no lock ever ends. -/
theorem lock_is_locked (ho : ∀ n, kap n = 1) (n : Nd) :
    lock tr kap δ g n = CompleteLoopGrant.locked δ (fun _ => g) (tr.rank n + 1) (tr.rank n) := by
  rw [lock_open hδ ho]
  unfold CompleteLoopGrant.locked
  rw [← sum_mul, geom_sum_eq (by linarith), ← neg_div_neg_eq, mul_comm]
  congr 2 <;> ring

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

omit [Fintype S] in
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


/-! ## What the lock gives: a floor under what everybody owns -/

section Floor

variable {S : Type u} [Fintype S] {W : VInf S I κ J} {lbar ℓ0 g c M : ℝ} {k : ℕ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ}

theorem lockEq_holds (h : LockEq W g c z a) (j : I) (n : IHist S) :
    lock (itree S) W.kap W.P.δ g n ≤ a j n := ((held_limits.1 (h.limits j)) n).1

/-- **Everybody owns for good (PROVED).** In any equilibrium with the lock, with financing open at the first date,
every household holds at least `g (1-δ)^i` out of a node that comes `i` closures after an open one, and that over `M` of all
claims. This is the limit itself divided by the most that capital can be. What is new is that an equilibrium
with votes and no last date has this limit in it, foreseen by all (`lock_loop`). -/
theorem owns_for_good (hδ : 0 < W.P.δ) (hδ1 : W.P.δ < 1) (hg : 0 ≤ g) (h : InfOK W lbar k)
    (hopen : ∀ n, (itree S).par n = none → W.kap n = 1) (hv : LockEq W g c z a)
    (hz : ∀ n, 0 < z n 0 ∧ z n 0 ≤ M) (j : I) (n : IHist S) :
    (1 - W.P.δ) ^ row (itree S) W.kap n * g ≤ a j n ∧
      (1 - W.P.δ) ^ row (itree S) W.kap n * g / M ≤ a j n / z n 0 := by
  have h1 := (lock_ge (tr := itree S) hδ hδ1 hg h.open_or hopen n).trans (lockEq_holds hv j n)
  have h2 : 0 ≤ (1 - W.P.δ) ^ row (itree S) W.kap n * g :=
    mul_nonneg (pow_nonneg (by linarith) _) hg
  exact ⟨h1, div_le_div₀ (h2.trans h1) h1 (hz n).1 (hz n).2⟩

/-- **Where financing never closes (PROVED)** the floor rises to `(g / δ) / M`. It is the floor of
`CompleteLoopGrant.lock_floor` with a lock that never ends. -/
theorem owns_open (hδ : 0 < W.P.δ) (hδ1 : W.P.δ < 1) (hg : 0 ≤ g) (ho : ∀ n, W.kap n = 1)
    (hv : LockEq W g c z a) (hz : ∀ n, 0 < z n 0 ∧ z n 0 ≤ M) (j : I) (n : IHist S) :
    g * ((1 - (1 - W.P.δ) ^ (n.1 + 1)) / W.P.δ) / M ≤ a j n / z n 0 := by
  have h1 := lockEq_holds hv j n
  rw [lock_open hδ ho] at h1
  have h2 : 0 ≤ g * ((1 - (1 - W.P.δ) ^ (n.1 + 1)) / W.P.δ) :=
    mul_nonneg hg (div_nonneg (sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))) hδ.le)
  exact div_le_div₀ (h2.trans h1) h1 (hz n).1 (hz n).2

omit [Fintype S] in
/-- What people get at a node is at least what they get at the floors of compute and capital. -/
theorem pay_ge (hfull : VHypT (W.full c) lbar M ch (fun _ => floorK W.toVData k g))
    (f : LockFit W.toVData lbar ℓ0 k g c M) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, floorK W.toVData k g ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S) :
    (W.prod.ω - (1 - W.tlo) * lbar) * W.prod.Y c (floorK W.toVData k g) ≤ wgN (W.full c) plain z n := by
  have hm0 : 0 < floorK W.toVData k g := hfull.ψ_pos n
  have e : wgN (W.full c) (hold (fun _ => floorK W.toVData k g) M) z = wgN (W.full c) plain z := by
    funext n; unfold wgN yN; rw [kN_plain (V := W.full c) fun n _ => hband n]
  rw [← e]
  refine (mul_le_mul_of_nonneg_left (hfull.mreg.Y_mono f.c_pos ?_ hm0 ?_)
    (sub_pos.2 hfull.wage_ok).le).trans (wage_low hfull hzB n)
  · unfold cFl
    rcases (W.full c).tr.par n with _ | i
    · exact f.c_le
    · exact le_rfl
  · unfold kFl
    rcases (W.full c).tr.par n with _ | i
    · exact f.floor_le
    · exact le_rfl

omit [Fintype S] in
/-- Every household is paid at least twice what is locked at a date. -/
theorem paid_twice (hfull : VHypT (W.full c) lbar M ch (fun _ => floorK W.toVData k g))
    (hℓ : ∀ j, ℓ0 ≤ W.lq * W.ℓ j)
    (f : LockFit W.toVData lbar ℓ0 k g c M) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, floorK W.toVData k g ≤ z n 0 ∧ z n 0 ≤ M) (j : I) (n : IHist S) :
    2 * g ≤ W.y c z j n := by
  have h1 := pay_ge hfull f hzB hband n
  have hm0 : 0 < floorK W.toVData k g := hfull.ψ_pos n
  have h2 := mul_pos (sub_pos.2 hfull.wage_ok) (hfull.mreg.Y_pos f.c_pos hm0)
  exact f.pay.trans (mul_le_mul ((hℓ j).trans (W.keep.lab_low j n)) h1 h2.le (lab_nonneg hfull j n))

end Floor

/-! ## The lock is a part of the grant -/

section Grant

open CompleteLoopGrant

variable {S : Type u} [Fintype S] {D : VData I κ J} {W : VInf S I κ J} {lbar θ g c M ch : ℝ} {k : ℕ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- The part of people's pay that a household gets from the grant alone. -/
noncomputable def grantPart (D : VData I κ J) (θ : ℝ) : ℝ := θ / (Fintype.card I : ℝ) / (D.prod.ω + θ)

theorem grantPart_pos [Nonempty I] (b : GrantBase D lbar θ) : 0 < grantPart D θ := by
  have h1 : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact div_pos (div_pos b.grant_pos h1) (by linarith [b.mreg.ω_pos, b.grant_pos])

theorem grantPart_le (b : GrantBase D lbar θ) (j : I) : grantPart D θ ≤ (grantD D θ).ℓ j :=
  div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg b.mreg.ω_pos.le (b.ℓ_nonneg j)))
    (by linarith [b.mreg.ω_pos, b.grant_pos])

omit [Fintype S] in
/-- **The grant pays for the lock (PROVED).** At every node a household's grant, less the part of the levy that
falls on it, is at least twice what is locked. So the lock is never an order to buy with wages. -/
theorem grant_covers (hω : 0 < D.prod.ω + θ) (hW : W.toVData = grantD D θ)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => floorK W.toVData k g))
    (f : LockFit W.toVData lbar (grantPart D θ) k g c M) (hzB : z ∈ ZBox (W.full c) M ch)
    (hband : ∀ n, floorK W.toVData k g ≤ z n 0 ∧ z n 0 ≤ M) (n : IHist S) :
    2 * g ≤ θ * yN (W.full c) plain z n / (Fintype.card I : ℝ)
      - grantPart D θ * ((1 - z n 2) * W.lam n * yN (W.full c) plain z n) := by
  refine (f.pay.trans (mul_le_mul_of_nonneg_left (pay_ge hfull f hzB hband n) f.ℓ0_pos.le)).trans
    (le_of_eq ?_)
  have e1 : (W.full c).prod.ω = D.prod.ω + θ := by
    show W.toVData.prod.ω = _; rw [hW]; rfl
  have e2 : grantPart D θ * (D.prod.ω + θ) = θ / (Fintype.card I : ℝ) := div_mul_cancel₀ _ hω.ne'
  unfold wgN
  rw [e1]
  show grantPart D θ * ((D.prod.ω + θ - (1 - z n 2) * W.lam n) * _) = _
  calc _ = grantPart D θ * (D.prod.ω + θ) * yN (W.full c) plain z n
        - grantPart D θ * ((1 - z n 2) * W.lam n * yN (W.full c) plain z n) := by ring
    _ = _ := by rw [e2]; ring

/-- **A part of an equal grant that can't be sold (PROVED).** Every household gets an equal part of `θ` of output, and
`g` of it at every open date is claims that can't be sold. Every small enough `g` fits every finite set of shocks
with at most `k` closures in a row and financing open at the first date. There is a vote equilibrium with no
last date that everybody foresees, the grant pays for the lock at every node, and nobody's part of
all claims falls below `(1-δ)^k g / M`. A household may have neither work nor claims at the start. -/
theorem locked_grant [Nonempty I] (b : GrantBase D lbar θ) (k : ℕ) :
    ∃ M g1, 0 < M ∧ 0 < g1 ∧ ∀ g, 0 < g → g ≤ g1 → ∃ c, 0 < c ∧
      ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J) [W.Plain],
        W.toVData = grantD D θ → InfOK W lbar k → (∀ n, (itree S).par n = none → W.kap n = 1) →
        ∃ (z : Plan (IHist S)) (a : I → IHist S → ℝ), LockEq W g c z a ∧
          (∀ n, 0 < z n 0 ∧ z n 0 ≤ M) ∧
          (∀ n, 2 * g ≤ θ * yN (W.full c) plain z n / (Fintype.card I : ℝ)
            - grantPart D θ * ((1 - z n 2) * W.lam n * yN (W.full c) plain z n)) ∧
          ∀ j n, (1 - D.P.δ) ^ k * g / M ≤ a j n / z n 0 := by
  have hB := grant_base b
  obtain ⟨M, g1, h1, H⟩ := lock_fits hB (grantPart_pos b) k
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hMp : 0 < M := by
    obtain ⟨c, f⟩ := H g1 h1 le_rfl
    exact b.reg.K0_pos.trans_le f.K0_le
  refine ⟨M, g1, hMp, h1, fun g hg hgg => ?_⟩
  obtain ⟨c, f⟩ := H g hg hgg
  refine ⟨c, f.c_pos, fun S _ _ _ W hP hW ho hopen => ?_⟩
  have hB' : VoteBase W.toVData lbar := by rw [hW]; exact hB
  have f' : LockFit W.toVData lbar (grantPart D θ) k g c M := by rw [hW]; exact f
  have hℓ : ∀ j, grantPart D θ ≤ W.lq * W.ℓ j := fun j => by
    rw [hP.lq, one_mul]
    show _ ≤ W.toVData.ℓ j
    rw [hW]; exact grantPart_le b j
  have hδ : W.P.δ = D.P.δ := by show W.toVData.P.δ = _; rw [hW]; rfl
  obtain ⟨ch, z, a, hv, hband, hzB, hfull⟩ := lock_loop hB' ho hopen hℓ f'
  have hz : ∀ n, 0 < z n 0 ∧ z n 0 ≤ M := fun n => ⟨(hfull.ψ_pos n).trans_le (hband n).1, (hband n).2⟩
  refine ⟨z, a, hv, hz, grant_covers (by linarith [b.mreg.ω_pos, b.grant_pos]) hW hfull f' hzB hband,
    fun j n => ?_⟩
  refine le_trans ?_ (owns_for_good hB'.δ_pos hB'.δ_lt_one hg.le ho hopen hv hz j n).2
  rw [hδ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hd.le (by linarith [b.δ_pos]) (ho.rows n)) hg.le) hMp.le

end Grant

/-! ## At given returns a lock is never a gain -/

section Cost

variable {S : Type u} [Fintype S] {W : VInf S I κ J} {g c : ℝ} {r : IHist S → ℝ}
  {y : I → IHist S → ℝ} {j : I} {p q : IHist S → ℝ}

/-- **The lock never makes a household better off at given returns and incomes (PROVED).** `p` is a best plan
without it. -/
theorem lock_no_gain (hδ : 0 < W.P.δ) (hδ1 : W.P.δ < 1) (hg : 0 ≤ g) (hk : ∀ n, W.kap n = 0 ∨ W.kap n = 1)
    (hbest : ∀ b, Limits (W.house c) j b → (∀ n, 0 < cN (W.house c) r y j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (atNum (W.house c) r y) 0 j b N ≤ valN (atNum (W.house c) r y) 0 j p N + ε)
    (hq : Limits (W.house c) j fun n => q n + held W g j n) (hq0 : ∀ n, 0 < cN (W.house c) r y j q n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, valN (atNum (W.house c) r y) 0 j q N ≤ valN (atNum (W.house c) r y) 0 j p N + ε :=
  hbest q (fun n => ⟨(lock_mem (tr := itree S) hδ hδ1 hg hk n).1.trans ((held_limits.1 hq) n).1,
    ((held_limits.1 hq) n).2⟩) hq0 ε hε

/-- **It is a loss where the household would hold less (PROVED).** If the best plan without the lock holds less than
what is locked at some node, then every plan with the lock is worse by one amount above zero, at
the same returns and incomes. -/
theorem lock_costs (hσ : 1 < W.σ j) (hπ : ∀ n, 0 < (W.house c).π j n) (hδ : 0 < W.P.δ) (hδ1 : W.P.δ < 1)
    (hg : 0 ≤ g) (hk : ∀ n, W.kap n = 0 ∨ W.kap n = 1)
    (hp : Limits (W.house c) j p) (hp0 : ∀ n, 0 < cN (W.house c) r y j p n)
    (hbest : ∀ b, Limits (W.house c) j b → (∀ n, 0 < cN (W.house c) r y j b n) → ∀ ε > 0,
      ∀ᶠ N in atTop, valN (atNum (W.house c) r y) 0 j b N ≤ valN (atNum (W.house c) r y) 0 j p N + ε)
    (hq : Limits (W.house c) j fun n => q n + held W g j n) (hq0 : ∀ n, 0 < cN (W.house c) r y j q n)
    (hless : ∃ n, p n < lock (itree S) W.kap W.P.δ g n) :
    ∃ η > 0, ∀ᶠ N in atTop,
      valN (atNum (W.house c) r y) 0 j q N + η ≤ valN (atNum (W.house c) r y) 0 j p N := by
  classical
  have hq' : Limits (W.house c) j q := fun n =>
    ⟨(lock_mem (tr := itree S) hδ hδ1 hg hk n).1.trans ((held_limits.1 hq) n).1, ((held_limits.1 hq) n).2⟩
  -- the two plans use different amounts at some node
  obtain ⟨n0, hn0⟩ : ∃ n, cN (W.house c) r y j p n ≠ cN (W.house c) r y j q n := by
    by_contra hno
    push Not at hno
    have hpq : ∀ n, p n = q n := by
      refine Tree.induction (itree S) (fun n => p n = q n) (fun n hn => ?_) fun n i hn ih => ?_
      · have h1 := hno n
        have e : ain (W.house c) j p n = ain (W.house c) j q n := by
          unfold ain; rw [show (W.house c).tr.par n = none from hn]
        unfold cN at h1; rw [e] at h1; linarith
      · have h1 := hno n
        have e : ain (W.house c) j p n = ain (W.house c) j q n := by
          unfold ain; rw [show (W.house c).tr.par n = some i from hn]; exact ih
        unfold cN at h1; rw [e] at h1; linarith
    obtain ⟨n, hn⟩ := hless
    rw [hpq] at hn
    exact absurd ((held_limits.1 hq) n).1 (not_le.2 hn)
  set m := CompleteLoopBorrowLimit.mix (1 / 2) p q with hm
  have hcm : ∀ n, cN (W.house c) r y j m n
      = 1 / 2 * cN (W.house c) r y j p n + 1 / 2 * cN (W.house c) r y j q n := fun n => by
    rw [hm]; unfold cN; rw [CompleteLoopBorrowLimit.ain_mix]; unfold CompleteLoopBorrowLimit.mix; ring
  have hm0 : ∀ n, 0 < cN (W.house c) r y j m n := fun n => by rw [hcm]; linarith [hp0 n, hq0 n]
  have hml : Limits (W.house c) j m := fun n => by
    refine ⟨?_, fun h0 => ?_⟩
    · rw [hm]; unfold CompleteLoopBorrowLimit.mix; linarith [(hp n).1, (hq' n).1]
    · rw [hm, CompleteLoopBorrowLimit.ain_mix]; unfold CompleteLoopBorrowLimit.mix
      linarith [(hp n).2 h0, (hq' n).2 h0]
  have hs := CompleteLoopTreeRange.crra_sconc (zero_lt_one.trans hσ) hσ.ne'
  set d := (W.house c).π j n0 * (crraUtility (W.σ j) (cN (W.house c) r y j m n0)
    - (1 / 2 * crraUtility (W.σ j) (cN (W.house c) r y j p n0)
      + 1 / 2 * crraUtility (W.σ j) (cN (W.house c) r y j q n0))) with hd
  have hd0 : 0 < d := by
    refine mul_pos (hπ n0) (sub_pos.2 ?_)
    have h1 := hs.2 (hp0 n0) (hq0 n0) hn0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [hcm]; exact h1
  have hval : ∀ (b : IHist S → ℝ), (∀ n, 0 < cN (W.house c) r y j b n) → ∀ N,
      valN (atNum (W.house c) r y) 0 j b N = dsum N fun n => (W.house c).π j n
        * crraUtility (W.σ j) (cN (W.house c) r y j b n) := fun b hb N => dsum_congr fun n _ => by
    show (W.house c).π j n * crraE (W.σ j) (cN (W.house c) r y j b n) = _
    rw [crraE_eq (hb n)]
  have hmid : ∀ N, n0.1 < N → 1 / 2 * valN (atNum (W.house c) r y) 0 j p N
      + 1 / 2 * valN (atNum (W.house c) r y) 0 j q N + d ≤ valN (atNum (W.house c) r y) 0 j m N :=
    fun N hN => by
    have e1 : dsum N (fun n => if n = n0 then d else 0) = d := by
      rw [dsum_one hN _ fun k hk => ite_eq_right hk, ite_eq_left rfl]
    rw [hval p hp0, hval q hq0, hval m hm0, ← dsum_cmul, ← dsum_cmul,
      ← CompleteLoopTreeGain.dsum_add]
    nth_rw 1 [← e1]
    rw [← CompleteLoopTreeGain.dsum_add]
    refine dsum_mono' (fun n => ?_) N
    by_cases hn : n = n0
    · subst hn
      rw [ite_eq_left rfl, hd]; linarith
    · rw [ite_eq_right hn, add_zero]
      have h1 := hs.concaveOn.2 (hp0 n) (hq0 n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h1
      rw [hcm]
      have := mul_le_mul_of_nonneg_left h1 (hπ n).le
      linarith
  refine ⟨d, hd0, ?_⟩
  filter_upwards [hbest m hml hm0 (d / 2) (half_pos hd0), eventually_gt_atTop n0.1] with N h1 h2
  linarith [hmid N h2]

end Cost

/-! ## In a certain future the less patient come back to the lock again and again -/

section Line

open CompleteLoopLongShare CompleteLoopVoteNode CompleteLoopVoteTreeChain

variable {W : VInf Unit I κ J} {lbar ℓ0 g c M ch : ℝ} {k : ℕ} {r : IHist Unit → ℝ}
  {yi yj : I → IHist Unit → ℝ} {i j : I} {p q : IHist Unit → ℝ}

/-- While a best plan carries something, a less patient household loses ground at every date. This is
`CompleteLoopLongShareWorkers.loses_ground` for any two best plans at one path of returns. -/
theorem plan_loses (hβi : 0 < W.P.β i) (hβj : 0 < W.P.β j) (hσ1 : 1 < W.σ j) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (hp : BestP W c r yi i p) (hq : BestP W c r yj j q) (hσ : W.σ i = W.σ j)
    {t : ℕ} (hi : 0 < p (at' t)) :
    eatP W c r yi i p (t + 1) / eatP W c r yj j q (t + 1)
      ≤ (W.P.β i / W.P.β j) ^ (1 / W.σ j) * (eatP W c r yi i p t / eatP W c r yj j q t) := by
  have hs0 : 0 < W.σ j := by linarith
  have hei : ∀ t, 0 < eatP W c r yi i p t := fun t => hp.pos _
  have hej : ∀ t, 0 < eatP W c r yj j q t := fun t => hq.pos _
  have hq' : 0 < W.P.β i / W.P.β j := div_pos hβi hβj
  have hθ0 := Real.rpow_pos_of_pos hq' (1 / W.σ j)
  have p1 := div_pos (hei (t + 1)) (hej (t + 1))
  have p0 := div_pos (hei t) (hej t)
  have e1 := plan_euler hβi (by rw [hσ]; exact hσ1) ho hk hp hi
  have e2 := plan_euler_ge hβj hσ1 ho hk hq t
  rw [hσ] at e1
  rw [← Real.rpow_le_rpow_iff_of_neg (mul_pos hθ0 p0) p1 (by linarith : -W.σ j < 0),
    Real.mul_rpow hθ0.le p0.le, ← Real.rpow_mul hq'.le,
    show 1 / W.σ j * -W.σ j = -1 by field_simp, Real.rpow_neg_one, inv_div,
    Real.div_rpow (hei t).le (hej t).le, Real.div_rpow (hei _).le (hej _).le]
  have x1 := Real.rpow_pos_of_pos (hei (t + 1)) (-W.σ j)
  have x2 := Real.rpow_pos_of_pos (hej (t + 1)) (-W.σ j)
  have x3 := Real.rpow_pos_of_pos (hej t) (-W.σ j)
  have x4 := Real.rpow_pos_of_pos (hei t) (-W.σ j)
  have hr : 0 < r (at' (t + 1)) := by
    rw [e1] at x4
    exact pos_of_mul_pos_right (pos_of_mul_pos_left x4 x1.le) hβi.le
  rw [e1, div_mul_div_comm, div_le_div_iff₀ (mul_pos hβi x3) x2]
  have := mul_le_mul_of_nonneg_left e2 (mul_pos (mul_pos hβi hr) x1).le
  nlinarith

/-- **A best plan of the less patient carries nothing again and again (PROVED).** The incomes may be any that
stay above `w > 0`. This is `CompleteLoopLongShareWorkers.runs_out` for plans. -/
theorem plan_runs_out (hβi : 0 < W.P.β i) (hβj : 0 < W.P.β j) (hσ1 : 1 < W.σ j) (ho : InfOK W lbar k)
    (hk : ∀ n, W.kap n = 1) (hF : 0 ≤ W.x0 i * W.P.K0) (hp : BestP W c r yi i p) (hq : BestP W c r yj j q)
    (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) (hr : ∀ n, 0 ≤ r n) {w B : ℝ} (hw0 : 0 < w)
    (hw : ∀ n, w ≤ yi i n) (hB : ∀ t, eatP W c r yj j q t ≤ B) (T : ℕ) :
    ∃ t, T ≤ t ∧ p (at' t) = 0 := by
  by_contra hno
  push Not at hno
  have ha : ∀ t, T ≤ t → 0 < p (at' t) := fun t ht =>
    lt_of_le_of_ne (hp.limits _).1 (hno t ht).symm
  have hσi : 1 < W.σ i := (show 1 < W.σ i by rw [hσ]; exact hσ1)
  have hne : W.σ i ≠ 1 := by linarith
  have hei : ∀ t, 0 < eatP W c r yi i p t := fun t => hp.pos _
  have hej : ∀ t, 0 < eatP W c r yj j q t := fun t => hq.pos _
  have hq' : 0 < W.P.β i / W.P.β j := div_pos (hβi) (hβj)
  set θ := (W.P.β i / W.P.β j) ^ (1 / W.σ j) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hq' _
  have hθ1 : θ < 1 := Real.rpow_lt_one hq'.le ((div_lt_one (hβj)).2 hβ)
    (by positivity)
  set q0 := eatP W c r yi i p T / eatP W c r yj j q T with hq0
  have hq0p : 0 < q0 := div_pos (hei T) (hej T)
  have hMp : 0 < B := (hej 0).trans_le (hB 0)
  -- consumption falls to nothing
  have hrat : ∀ s, eatP W c r yi i p (T + s) / eatP W c r yj j q (T + s) ≤ q0 * θ ^ s := fun s => by
    induction s with
    | zero => rw [pow_zero, mul_one]; exact le_rfl
    | succ s ih =>
      refine (plan_loses hβi hβj hσ1 ho hk hp hq hσ (ha (T + s) (by omega))).trans ?_
      rw [pow_succ]
      have := mul_le_mul_of_nonneg_left ih hθ0.le
      linarith
  have hfall : ∀ s, eatP W c r yi i p (T + s) ≤ B * q0 * θ ^ s := fun s => by
    have h1 := (div_le_iff₀ (hej (T + s))).1 (hrat s)
    have h2 := mul_le_mul_of_nonneg_left (hB (T + s)) (mul_pos hq0p (pow_pos hθ0 s)).le
    linarith
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℕ, B * q0 * θ ^ s0 < w := by
    have h1 : Tendsto (fun s : ℕ => B * q0 * θ ^ s) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1).const_mul (B * q0)
    exact (h1.eventually_lt_const hw0).exists
  set T1 := T + s0 with hT1
  have hlow : ∀ t, T1 ≤ t → eatP W c r yi i p t < w := fun t ht => by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ t by omega)
    refine (hfall s).trans_lt (lt_of_le_of_lt ?_ hs0)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ0.le hθ1.le (by omega))
      (mul_pos hMp hq0p).le
  -- so eating all income from then on is better
  set pp : IHist Unit → ℝ := fun n => if n.1 < T1 then p n else 0 with hpp
  have hp0 : ∀ n, 0 ≤ pp n := fun n => by
    rw [hpp]; dsimp only; split_ifs
    · exact (hp.limits n).1
    · exact le_rfl
  have hain0 : ∀ n, 0 ≤ ain (W.house c) i pp n := fun n => by
    unfold ain
    rcases (W.house c).tr.par n with _ | m
    · exact hF
    · exact hp0 m
  have hbefore : ∀ t, t < T1 → cN (W.house c) r yi i pp (at' t) = eatP W c r yi i p t :=
    fun t ht => by
      unfold eatP cN
      have e1 : pp (at' t) = p (at' t) := ite_eq_left ht
      rcases t with _ | t
      · rw [ain_zero, ain_zero, e1]
      · have e2 : pp (at' t) = p (at' t) := ite_eq_left (show t < T1 by omega)
        rw [ain_succ, ain_succ, e1, e2]
  have hafter : ∀ t, T1 ≤ t → w ≤ cN (W.house c) r yi i pp (at' t) := fun t ht => by
    unfold cN
    have e1 : pp (at' t) = 0 := ite_eq_right (not_lt.2 ht)
    rw [e1, sub_zero]
    have := mul_nonneg (hr (at' t)) (hain0 (at' t))
    linarith [hw (at' t)]
  have hpos : ∀ n, 0 < cN (W.house c) r yi i pp n := fun n => by
    rw [at_eq n]
    by_cases ht : n.1 < T1
    · rw [hbefore _ ht]; exact hei _
    · exact hw0.trans_le (hafter _ (not_lt.1 ht))
  have hlim : Limits (W.house c) i pp := fun n =>
    ⟨hp0 n, fun h0 => absurd ((hk n).symm.trans h0) one_ne_zero⟩
  have hmono : ∀ t, crraUtility (W.σ i) (eatP W c r yi i p t)
      ≤ crraUtility (W.σ i) (cN (W.house c) r yi i pp (at' t)) := fun t => by
    by_cases ht : t < T1
    · rw [hbefore _ ht]
    · exact CompleteLoopTreeRange.crra_mono (by linarith) hne (hei t)
        ((hlow t (not_lt.1 ht)).le.trans (hafter t (not_lt.1 ht)))
  have hstrict : crraUtility (W.σ i) (eatP W c r yi i p T1)
      < crraUtility (W.σ i) (cN (W.house c) r yi i pp (at' T1)) := by
    have h5 : eatP W c r yi i p T1 < cN (W.house c) r yi i pp (at' T1) :=
      (hlow T1 le_rfl).trans_le (hafter T1 le_rfl)
    obtain ⟨h6, h7⟩ := crra_supergradient_general (by linarith : 0 < W.σ i) hne (hpos (at' T1))
    have h8 := h7 _ (hei T1)
    have h9 := mul_pos h6 (sub_pos.2 h5)
    linarith
  set η := W.P.β i ^ T1 * (crraUtility (W.σ i) (cN (W.house c) r yi i pp (at' T1))
    - crraUtility (W.σ i) (eatP W c r yi i p T1)) with hη
  have hη0 : 0 < η := mul_pos (pow_pos (hβi) _) (sub_pos.2 hstrict)
  obtain ⟨N, hN, hNT⟩ := ((hp.best pp hlim hpos (η / 2) (by linarith)).and
    (eventually_gt_atTop T1)).exists
  rw [CompleteLoopHoursNoRule.val_line ho hpos,
    CompleteLoopHoursNoRule.val_line ho hp.pos] at hN
  have hsum : η ≤ ∑ s ∈ range N, (W.P.β i ^ s
        * crraUtility (W.σ i) (cN (W.house c) r yi i pp (at' s))
      - W.P.β i ^ s * crraUtility (W.σ i) (cN (W.house c) r yi i p (at' s))) := by
    refine le_trans (le_of_eq ?_) (single_le_sum (fun s _ => ?_) (mem_range.2 hNT))
    · rw [hη, mul_sub]; rfl
    · rw [← mul_sub]
      exact mul_nonneg (pow_pos (hβi) _).le (sub_nonneg.2 (hmono s))
  rw [sum_sub_distrib] at hsum
  linarith

/-- A household's plan with the lock, counted from what is locked, is a best plan at the incomes left after
the lock. -/
theorem lock_plan [W.Plain] {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ} (h : LockEq W g c z a) (j : I) :
    BestP W c (W.r c z) (lift (itree Unit) (held W g) (W.r c z) (W.y c z)) j
      (fun n => a j n + held W g j n) := by
  have hcl : ∀ (b : IHist Unit → ℝ) n, cN (W.house c) (W.r c z)
      (lift (itree Unit) (held W g) (W.r c z) (W.y c z)) j (fun n => b n + held W g j n) n
      = cN (W.house c) (W.r c z) (W.y c z) j b n := fun b n =>
    cN_lift (T := W.house c) (a := fun _ => b) j n
  refine ⟨h.limits j, fun n => by rw [hcl]; exact h.pos j n, fun b hb hb0 ε hε => ?_⟩
  have e : b = fun n => (b n - held W g j n) + held W g j n := by funext n; ring
  have hv : ∀ (b : IHist Unit → ℝ) N, valN (atNum (W.house c) (W.r c z)
      (lift (itree Unit) (held W g) (W.r c z) (W.y c z))) 0 j (fun n => b n + held W g j n) N
      = valN (W.at c z (W.y c z)) 0 j b N := fun b N => dsum_congr fun n _ => by
    show _ * crraE _ (cN (W.house c) (W.r c z)
      (lift (itree Unit) (held W g) (W.r c z) (W.y c z)) j (fun n => b n + held W g j n) n) = _
    rw [hcl]; rfl
  rw [e]
  simp only [hv]
  refine h.best j _ (by rw [← e]; exact hb) (fun n => ?_) ε hε
  rw [← hcl, ← e]; exact hb0 n

theorem links_of_lock (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {z : Plan (IHist Unit)}
    {a : I → IHist Unit → ℝ} (hg : 0 ≤ g) (hv : LockEq W g c z a)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => floorK W.toVData k g))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, floorK W.toVData k g ≤ z n 0 ∧ z n 0 ≤ M)
    (n : IHist Unit) : NodeLinks (W.full c) z a n ∧ kN (W.full c) plain z n ≤ M := by
  have hK : ∀ n, 0 < kN (W.full c) plain z n ∧ kN (W.full c) plain z n ≤ M := fun n => by
    unfold kN
    rcases (W.full c).tr.par n with _ | p
    · exact ⟨b.reg.K0_pos, hfull.K0_le⟩
    · exact ⟨(hfull.ψ_pos p).trans_le (hband p).1, (hband p).2⟩
  have hf : ∀ n, Inner (W.full c) n → baseN (W.full c) z n ≤ topN (W.full c) plain z n :=
    fun n hi => by
      have := base_le_top hfull hzB n
      rwa [topN_plain (V := W.full c) (ψ := fun _ => floorK W.toVData k g) (M := M)
        (fun n _ => hband n) hi] at this
  have hl : ∀ j, Limits (W.house c) j (a j) := fun j n =>
    ⟨(lock_mem (tr := itree Unit) b.δ_pos b.δ_lt_one hg ho.open_or n).1.trans (lockEq_holds hv j n),
      ((held_limits.1 (hv.limits j)) n).2⟩
  exact ⟨node_links (V := W.full c) b ho.lam_nonneg ho.lam_le
    ⟨hl, hv.pos, hv.clear, hv.build, hv.split_mem, hv.share_mem⟩ (fun n => (hK n).1)
      (fun n => cap_pos hfull hzB n) hf n, (hK n).2⟩

/-- **The less patient come back to the lock again and again (PROVED).** A certain future with financing always
open. Two households have the same curvature and the first is less patient. After every date there is
a later one at which the first holds exactly what is locked, and no claim more. -/
theorem back_to_lock [W.Plain] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hk : ∀ n, W.kap n = 1)
    {z : Plan (IHist Unit)} {a : I → IHist Unit → ℝ} (hv : LockEq W g c z a)
    (hℓ : ∀ j, ℓ0 ≤ W.lq * W.ℓ j) (f : LockFit W.toVData lbar ℓ0 k g c M)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => floorK W.toVData k g))
    (hzB : z ∈ ZBox (W.full c) M ch) (hband : ∀ n, floorK W.toVData k g ≤ z n 0 ∧ z n 0 ≤ M)
    (hσ : W.σ i = W.σ j) (hβ : W.P.β i < W.P.β j) :
    ∃ᶠ t in atTop, a i (at' t) = lock (itree Unit) W.kap W.P.δ g (at' t) := by
  have hg := f.g_pos
  have hl := links_of_lock b ho hg.le hv hfull hzB hband
  have hret : ∀ n, 1 - W.P.δ ≤ W.r c z n := fun n =>
    CompleteLoopGroupExit.return_left (W := W) b (hl n).1
  have hd : 0 < 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hin := lockIn_nonneg (tr := itree Unit) b.δ_pos b.δ_lt_one hg.le ho.open_or
  have hw : ∀ n, g ≤ lift (itree Unit) (held W g) (W.r c z) (W.y c z) i n := fun n => by
    have h1 := paid_twice hfull hℓ f hzB hband i n
    have h2 := lock_eq (tr := itree Unit) (kap := W.kap) (δ := W.P.δ) (g := g) n
    rw [hk] at h2
    have h3 := mul_le_mul_of_nonneg_right (hret n) (hin n)
    unfold lift
    rw [bef_held]; unfold held
    linarith
  rw [frequently_atTop]
  intro T
  obtain ⟨t, h1, h2⟩ := plan_runs_out (b.reg.β_pos i) (b.reg.β_pos j) (b.σ_gt_one j) ho hk
    (mul_nonneg (b.x0_nonneg i) b.reg.K0_pos.le) (lock_plan hv i) (lock_plan hv j) hσ hβ
    (fun n => hd.le.trans (hret n)) hg hw
    (fun t => (le_of_eq (cN_lift (T := W.house c) (a := a) j (at' t))).trans
      (CompleteLoopLongShareWorkers.eat_le b ho (fun n => ((hfull.ψ_pos n).trans_le (hband n).1).le)
        (fun n => (hl n).1) (fun n => (hl n).2) j t)) T
  refine ⟨t, h1, ?_⟩
  unfold held at h2; linarith

end Line

/-! ## Yearly numbers -/

section Witness

open CompleteLoopGrant CompleteLoopLongShare CompleteLoopLongShareWorkers CompleteLoopOneOutcome
open CompleteLoopTreeRangeWitness (scarceP)
open CompleteLoopCapitalRange (ordP)

theorem pair_bse (K : ℝ) : bse pairP K = 16 * K ^ (33 / 100 : ℝ) := by
  show 16 * K ^ (33 / 100 : ℝ) * 1 ^ _ = _
  rw [Real.one_rpow, mul_one]

theorem pair_uc : uc pairP = 4 := by
  norm_num [uc, JointComputeFactorChoice.unitCost, pairP, twinP, scarceP, ordP, witY]

theorem pair_D (K : ℝ) : computeAt pairP K = (1 / 80 * bse pairP K) ^ (20 / 19 : ℝ) := by
  have h1 : pairP.γ = 1 / 20 := by norm_num [pairP, twinP, scarceP, ordP]
  show (pairP.γ * bse pairP K / uc pairP) ^ (1 / (1 - pairP.γ)) = _
  rw [h1, pair_uc]
  congr 1
  · ring
  · norm_num

/-- At a capital of 4096 full output is no more than what wears out. -/
theorem pair_top : outY pairP 4096 ≤ 2 / 25 * 4096 := by
  have hB : bse pairP 4096 ≤ 256 := by
    rw [pair_bse, show (4096 : ℝ) = 2 ^ (12 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    have : (2 : ℝ) ^ ((12 : ℝ) * (33 / 100)) ≤ 2 ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    norm_num at this ⊢; linarith
  have hB0 : 0 < bse pairP 4096 := bse_pos pairP_regular (by norm_num)
  have h2 : (16 / 5 : ℝ) ≤ 2 ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (z := 4) (by norm_num) (by positivity) (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hC : computeAt pairP 4096 ≤ 4 := by
    rw [pair_D]
    calc _ ≤ ((2 : ℝ) ^ (7 / 4 : ℝ)) ^ (20 / 19 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (35 / 19 : ℝ) := by rw [← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by norm_num
  have hC0 : 0 < computeAt pairP 4096 := computeAt_pos pairP_regular (by norm_num)
  have h3 : (4 : ℝ) ^ (1 / 20 : ℝ) ≤ 5 / 4 := by
    rw [← Real.rpow_le_rpow_iff (z := 20) (by positivity) (by norm_num) (by norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h1 : pairP.γ = 1 / 20 := by norm_num [pairP, twinP, scarceP, ordP]
  show bse pairP 4096 * computeAt pairP 4096 ^ pairP.γ ≤ _
  rw [h1]
  have h4 := (Real.rpow_le_rpow hC0.le hC (by norm_num : (0 : ℝ) ≤ 1 / 20)).trans h3
  have h5 := mul_le_mul hB h4 (Real.rpow_nonneg hC0.le _) (by norm_num)
  linarith

/-- With capital of 1/128 and compute of 1/256 the economy makes at least 2, and wants more compute. -/
theorem pair_low : 2 ≤ outC pairP (1 / 256) (1 / 128) ∧ 1 / 256 ≤ computeAt pairP (1 / 128) := by
  have e1 : (1 / 128 : ℝ) = 2 ^ (-7 : ℝ) := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have e2 : (1 / 256 : ℝ) = 2 ^ (-8 : ℝ) := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have h1 : pairP.γ = 1 / 20 := by norm_num [pairP, twinP, scarceP, ordP]
  have hB : bse pairP (1 / 128) = 2 ^ (169 / 100 : ℝ) := by
    rw [pair_bse, e1, ← Real.rpow_mul (by norm_num), show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num)]
    norm_num
  have hY : 2 ≤ bse pairP (1 / 128) * (1 / 256) ^ pairP.γ := by
    rw [hB, h1, e2, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hB2 : 2 ≤ bse pairP (1 / 128) := by
    rw [hB]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hD : 1 / 256 ≤ computeAt pairP (1 / 128) := by
    rw [pair_D, e2]
    calc (2 : ℝ) ^ (-8 : ℝ) ≤ 2 ^ ((-6 : ℝ) * (20 / 19)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (2 ^ (-6 : ℝ)) ^ (20 / 19 : ℝ) := Real.rpow_mul (by norm_num) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by
          rw [Real.rpow_neg (by norm_num)]; norm_num; linarith) (by norm_num)
  refine ⟨le_min (hY.trans ?_) hY, hD⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hD (by rw [h1]; norm_num)) (by linarith)

/-- **A lock of 1/256 a year fits the yearly economy with a grant of 1% (PROVED).** Capital starts at 64. -/
theorem idle_fit : LockFit (grantD idleD (1 / 100)) (1 / 50) (grantPart idleD (1 / 100)) 0 (1 / 256)
    (1 / 256) 4096 := by
  have hK0 : (grantD idleD (1 / 100)).P.K0 = 64 := by
    norm_num [grantD, idleD, pairW, pairP, twinP, scarceP, ordP, witY]
  have hω : idleD.prod.ω = 62 / 100 := by
    norm_num [idleD, pairW, fixedL, pairP, twinP, scarceP, ordP]
  have hω' : (grantD idleD (1 / 100)).prod.ω = 63 / 100 := by
    show idleD.prod.ω + 1 / 100 = _; rw [hω]; norm_num
  have hpart : grantPart idleD (1 / 100) = 1 / 126 := by
    unfold grantPart; rw [hω]; simp; norm_num
  have hfl : floorK (grantD idleD (1 / 100)) 0 (1 / 256) = 1 / 128 := by unfold floorK; simp; norm_num
  obtain ⟨h1, h2⟩ := pair_low
  exact
    { g_pos := by norm_num
      floor_le := by rw [hfl, hK0]; norm_num
      K0_le := by rw [hK0]; norm_num
      top_le := by
        have e : (grantD idleD (1 / 100)).P.δ = 2 / 25 := by
          norm_num [grantD, idleD, pairW, pairP, twinP, scarceP, ordP]
        rw [e]; exact pair_top
      c_pos := by norm_num
      c_le := by
        have e : capTot (grantD idleD (1 / 100)).P = 1 := by
          show ∑ j : Fin 1, (1 : ℝ) = 1; simp
        rw [e]; norm_num
      c_dem := by rw [hfl]; exact h2
      rent := fun C K hC hK => by
        rw [hfl] at hK
        have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) hC
        have hK1 : 0 < K := lt_of_lt_of_le (by norm_num) hK
        show 100 * (1 / 256 - (1 - 1 / 5) * C) ≤ rentC pairP C K
        rcases le_total (5 / 1024) C with h | h
        · exact le_trans (by linarith) (rentC_nonneg pairP_regular
            (by norm_num [pairP, twinP, scarceP, ordP]) hC0 hK1)
        · have h3 := h1.trans (outC_mono pairP_regular (by norm_num) hC (by norm_num) hK)
          have h4 : pairP.γ = 1 / 20 := by norm_num [pairP, twinP, scarceP, ordP]
          have h5 := (min_le_right (computeAt pairP K) C).trans h
          unfold rentC
          rw [h4, pair_uc]
          linarith
      ℓ0_pos := by rw [hpart]; norm_num
      pay := by
        rw [hpart, hfl, hω']
        have h3 : 2 ≤ (grantD idleD (1 / 100)).prod.Y (1 / 256) (1 / 128) := h1
        have h4 : (grantD idleD (1 / 100)).tlo = 0 := rfl
        rw [h4]
        linarith }

/-- **One economy, with the grant sold and with a part of it locked (PROVED).** Yearly numbers. The second
household never works, holds half of all claims at the start and is less patient, `0.94` against
`0.96`. Everybody gets half of a grant of 1% of output. Capital starts at 64.

With the whole grant free to sell there is a vote equilibrium in which the second household holds no claims
at dates that never stop coming.

With claims worth 1/256 a year locked out of each grant there is a vote equilibrium in which nobody's part of
all claims is below 1/100000 from the 23rd date on. The second household comes back to exactly what is
locked at dates that never stop coming. The numbers are small. They are what this proof gives and not the
best ones.

These are two equilibria that exist, one for each rule. It is not said that every equilibrium with the lock
differs from every one without it. The floor itself holds in every equilibrium with the lock whose capital
stays under the bound (`owns_for_good`). -/
theorem lock_witness :
    (∃ (c : ℝ) (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ), idleW.VoteEq c z a ∧
      (∀ n, 0 < z n 0) ∧ ∃ᶠ t in atTop, a 1 (at' t) / z (at' t) 0 = 0) ∧
    ∃ (z : Plan (IHist Unit)) (a : Fin 2 → IHist Unit → ℝ), LockEq idleW (1 / 256) (1 / 256) z a ∧
      (∀ n, 0 < z n 0 ∧ z n 0 ≤ 4096) ∧
      (∀ j t, 22 ≤ t → 1 / 100000 ≤ a j (at' t) / z (at' t) 0) ∧
      ∃ᶠ t in atTop, a 1 (at' t) = 1 / 256 * ((1 - (23 / 25) ^ (t + 1)) / (2 / 25)) := by
  constructor
  · obtain ⟨c, -, z, a, h1, -, -, -, -, h2, h3⟩ := grant_witness
    exact ⟨c, z, a, h1, h2, h3⟩
  have b : VoteBase idleW.toVData (1 / 50) := grant_base idleD_grant
  have ho : InfOK idleW (1 / 50) 0 := line_ok rfl rfl rfl
  have hk : ∀ n, idleW.kap n = 1 := fun _ => rfl
  have hδ : idleW.P.δ = 2 / 25 := by
    norm_num [idleW, grantD, idleD, pairW, pairP, twinP, scarceP, ordP]
  have hℓ : ∀ j, grantPart idleD (1 / 100) ≤ idleW.lq * idleW.ℓ j := fun j => by
    rw [show idleW.lq = 1 from rfl, one_mul]; exact grantPart_le idleD_grant j
  obtain ⟨ch, z, a, hv, hband, hzB, hfull⟩ := lock_loop (W := idleW) b ho (fun _ _ => rfl) hℓ idle_fit
  have hz : ∀ n, 0 < z n 0 ∧ z n 0 ≤ 4096 := fun n =>
    ⟨(hfull.ψ_pos n).trans_le (hband n).1, (hband n).2⟩
  refine ⟨z, a, hv, hz, fun j t ht => ?_, ?_⟩
  · refine le_trans ?_ (owns_open b.δ_pos b.δ_lt_one (by norm_num) hk hv hz j (at' t))
    have h1 : (1 - idleW.P.δ) ^ ((at' t).1 + 1) ≤ (23 / 25) ^ 23 := by
      rw [hδ, show (1 : ℝ) - 2 / 25 = 23 / 25 by norm_num]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by show 23 ≤ t + 1; omega)
    have h2 : ((23 : ℝ) / 25) ^ 23 ≤ 4 / 25 := by norm_num
    have h3 := h1.trans h2
    rw [hδ] at h3 ⊢
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · refine (back_to_lock (W := idleW) b ho hk hv hℓ idle_fit hfull hzB hband (i := 1) (j := 0) rfl
      (by show pairP.β 1 < pairP.β 0; norm_num [pairP])).mono fun t ht => ?_
    rw [ht, lock_open b.δ_pos hk, hδ]
    show _ * ((1 - (1 - 2 / 25) ^ (t + 1)) / _) = _
    norm_num

end Witness

end CompleteLoopLock

#print axioms CompleteLoopLock.lock_eq
#print axioms CompleteLoopLock.lockIn_child
#print axioms CompleteLoopLock.lock_zero
#print axioms CompleteLoopLock.lock_mem
#print axioms CompleteLoopLock.lockIn_nonneg
#print axioms CompleteLoopLock.lock_ge
#print axioms CompleteLoopLock.lock_open
#print axioms CompleteLoopLock.lock_is_locked
#print axioms CompleteLoopLock.LockOK.bef_neg
#print axioms CompleteLoopLock.LockOK.bef_sum
#print axioms CompleteLoopLock.lock_low
#print axioms CompleteLoopLock.numsK_mem
#print axioms CompleteLoopLock.held_lock
#print axioms CompleteLoopLock.lock_band
#print axioms CompleteLoopLock.nums_plain
#print axioms CompleteLoopLock.lims_limit
#print axioms CompleteLoopLock.invest_unbeaten_lock
#print axioms CompleteLoopLock.lock_fits
#print axioms CompleteLoopLock.lockEq_zero
#print axioms CompleteLoopLock.bef_held
#print axioms CompleteLoopLock.held_limits
#print axioms CompleteLoopLock.lock_loop
#print axioms CompleteLoopLock.lockEq_holds
#print axioms CompleteLoopLock.owns_for_good
#print axioms CompleteLoopLock.owns_open
#print axioms CompleteLoopLock.pay_ge
#print axioms CompleteLoopLock.paid_twice
#print axioms CompleteLoopLock.grantPart_pos
#print axioms CompleteLoopLock.grantPart_le
#print axioms CompleteLoopLock.grant_covers
#print axioms CompleteLoopLock.locked_grant
#print axioms CompleteLoopLock.lock_no_gain
#print axioms CompleteLoopLock.lock_costs
#print axioms CompleteLoopLock.plan_loses
#print axioms CompleteLoopLock.plan_runs_out
#print axioms CompleteLoopLock.lock_plan
#print axioms CompleteLoopLock.links_of_lock
#print axioms CompleteLoopLock.back_to_lock
#print axioms CompleteLoopLock.pair_bse
#print axioms CompleteLoopLock.pair_uc
#print axioms CompleteLoopLock.pair_D
#print axioms CompleteLoopLock.pair_top
#print axioms CompleteLoopLock.pair_low
#print axioms CompleteLoopLock.idle_fit
#print axioms CompleteLoopLock.lock_witness
