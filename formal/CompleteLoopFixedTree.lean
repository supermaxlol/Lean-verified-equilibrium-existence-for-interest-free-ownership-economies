/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopFixedHouse
import CompleteLoopBorrowTree

/-!
# Loans with a fixed payment on a finite tree

This is a step for a comparison. The core has no loan with a fixed interest. The economy is that of
`CompleteLoopVoteTree`. Beside claims, households may lend and owe at a fixed payment. What `j` owes for
the next date is at most `D j n`. Loans add up to zero at every node, at a price `q n`.

## PROVED

- `fixed_point_loans`: on every finite tree there are prices of loans, decisions and best plans at which claims add
  up to capital and loans add up to zero. The ballots are read with a small smoothing, `sg N`.
- `price_clears`: the reason. The price of a loan stays between zero and `1 / (1 - δ)`. At the top nobody lends, since
  claims keep at least `1 - δ` of their worth at every next node. At zero nobody owes. So demand and supply
  meet in between.
- `loans_range`: capital stays in the band of the core. What one gets from loans another gives, so goods
  are as in the core.
- `fixed_on_every_tree`: from primitives, one band and one `ε > 0` serve every finite tree and all limits up to `ε` times a
  household's labour.

## Limits

- The tree is finite, every household works, the ballots are smoothed, and holding a loan is a little disliked. All
  four are devices. They go away together in the limit, in `CompleteLoopFixedForever`.
- A price above one is not ruled out. Then the interest is below zero, but not below `-δ`.
-/

namespace CompleteLoopFixedTree

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma CompleteLoopVoteTreeRange
open CompleteLoopTreeRange (flat Btop_nonneg)
open CompleteLoopNodeRange (FamEdges row)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopFixedHouse

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

section Defs

variable (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (q : Nd → ℝ) (a d : I → Nd → ℝ)

/-- Meals with claims and loans. -/
noncomputable def cF (j : I) (n : Nd) : ℝ := ct (fr V) (nums V ρ z).1 (nums V ρ z).2 q j (a j, d j) n

/-- Marginal utility at the meals `c`, with chances and patience. At the core's meals it is
`CompleteLoopVoteTree.mu`. -/
noncomputable def mG (c : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  V.P.β j ^ V.tr.rank n * V.pr n * c j n ^ (-V.σ j)

open Classical in
/-- What one more unit of investment at `n` is worth at the weights `m`. At the core's weights it is
`CompleteLoopVoteTree.dInv`. -/
noncomputable def dIm [Fintype Nd] (m : I → Nd → ℝ) (n : Nd) (j : I) : ℝ :=
  -(m j n * xN V ρ z a n j)
    + ∑ k, if V.tr.par k = some n then m j k * mInc V ρ z a k j / V.bc else 0

variable [Fintype Nd]

/-- **An equilibrium with fixed loans on a finite tree**, with the devices of the proof: a dislike `κ` of loans, a
top `U` on lending, and ballots smoothed by `sg N`. -/
structure FixT (D : I → Nd → ℝ) (U : Nd → ℝ) (κ : ℝ) (N : ℕ) : Prop where
  best : ∀ j, BestJ (fr V) (V.σ j) κ (D j) U (nums V ρ z).1 (nums V ρ z).2 q j (a j, d j)
  price : ∀ n, 0 ≤ q n ∧ q n ≤ 1 / (1 - V.P.δ)
  clear : ∀ n, z n 0 = ∑ j, a j n
  loans : ∀ n, ∑ j, d j n = 0
  build : ∀ n, z n 1 = capOut V ρ z n
  split : ∀ n, z n 2 = clamp (V.lo n) (V.hi n) (z n 2 + ∑ j, (V.rl n).weights (vw V ρ z a n) j
    * sg N (V.lab j n - xN V ρ z a n j))
  invest : ∀ n, z n 3 = clamp 0 1 (z n 3 + ∑ j, (V.rl n).weights (vw V ρ z a n) j
    * sg N (dIm V ρ z a (mG V (cF V ρ z q a d)) n j))

end Defs

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch mm : ℝ} {ψ : Nd → ℝ}

/-- **Supply meets demand (PROVED).** The price moves with what is left over. It can't stop at an end with
something left over, since at the top nobody lends and at zero nobody owes. -/
theorem price_clears {r : Nd → ℝ} {y : I → Nd → ℝ} {q : Nd → ℝ} {a d : I → Nd → ℝ} {D : I → Nd → ℝ}
    {U : Nd → ℝ} {kp : ℝ} (hσ : ∀ j, 1 < V.σ j) (hπ : ∀ j n, 0 < (fr V).π j n) (hkp : 0 < kp)
    (hδ : V.P.δ < 1) (hr : ∀ n, 1 - V.P.δ ≤ r n) (hD : ∀ j n, 0 ≤ D j n) (hU : ∀ n, 0 ≤ U n)
    (hb : ∀ j, BestJ (fr V) (V.σ j) kp (D j) U r y q j (a j, d j)) {n : Nd} (hop : V.kap n ≠ 0)
    (hq : q n ∈ Set.Icc 0 (1 / (1 - V.P.δ)))
    (he : q n = clamp 0 (1 / (1 - V.P.δ)) (q n + ∑ j, d j n)) : ∑ j, d j n = 0 := by
  have hd : 0 < 1 - V.P.δ := by linarith
  have hσ0 : ∀ j, 0 < V.σ j := fun j => by linarith [hσ j]
  unfold clamp at he
  rcases lt_trichotomy (∑ j, d j n) 0 with h | h | h
  · -- too much is owed, so the price is zero, but then nobody owes
    have h0 : q n = 0 := by
      by_contra hne
      have h1 : 0 < q n := lt_of_le_of_ne hq.1 (Ne.symm hne)
      have h2 : min (1 / (1 - V.P.δ)) (q n + ∑ j, d j n) ≤ q n + ∑ j, d j n := min_le_right _ _
      have h3 : max 0 (min (1 / (1 - V.P.δ)) (q n + ∑ j, d j n)) < q n := max_lt h1 (by linarith)
      linarith
    exact absurd h (not_lt.mpr (sum_nonneg fun j _ =>
      nobody_owes (hσ0 j) (hσ j).ne' (hπ j) hkp (hb j) (hD j n) (hU n) h0))
  · exact h
  · have h0 : q n = 1 / (1 - V.P.δ) := by
      by_contra hne
      have h1 : q n < 1 / (1 - V.P.δ) := lt_of_le_of_ne hq.2 hne
      have h2 : q n < min (1 / (1 - V.P.δ)) (q n + ∑ j, d j n) := lt_min h1 (by linarith)
      have h3 := le_max_right 0 (min (1 / (1 - V.P.δ)) (q n + ∑ j, d j n))
      linarith
    exact absurd h (not_lt.mpr (sum_nonpos fun j _ =>
      nobody_lends (hσ0 j) (hσ j).ne' (hπ j) hkp (hb j) (hD j n) (hU n) hop (one_div_pos.mpr hd).le hd.le
        h0.ge fun c _ => by
          have := mul_le_mul_of_nonneg_right (hr c) (one_div_pos.mpr hd).le
          rwa [mul_one_div_cancel hd.ne'] at this))

/-- **An equilibrium with fixed loans on a finite tree (PROVED)**, with capital read in a band and with the
devices of the proof. -/
theorem fixed_point_loans [Nonempty Nd] (h : VHypT V lbar M ch ψ) (hℓ : ∀ j, 0 < V.ℓ j) (hδ1 : V.P.δ < 1)
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) {D : I → Nd → ℝ} {U : Nd → ℝ} (hD : ∀ j n, 0 ≤ D j n)
    (hU : ∀ n, 0 ≤ U n) (hDU : ∀ n, V.kap n ≠ 0 ∨ (U n = 0 ∧ ∀ j, D j n = 0)) {kp : ℝ} (hkp : 0 < kp)
    (N : ℕ) : ∃ MM z q a d, z ∈ ZBox V MM ch ∧ FixT V (hold ψ M) z q a d D U kp N := by
  classical
  obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := house_lift h hℓ
  have hd : 0 < 1 - V.P.δ := by linarith
  set Q := 1 / (1 - V.P.δ) with hQd
  have hQ : 0 ≤ Q := (one_div_pos.mpr hd).le
  have hRb := RbV_nonneg h hmm
  have hYb : 0 ≤ YbV V M + 0 := by rw [add_zero]; exact YbV_nonneg h
  set E := frame V fun j => flat (V.σ j) δ with hE
  set Db := ∑ n, ∑ j, D j n with hDb
  set Ub := ∑ n, U n with hUb
  have hDb0 : 0 ≤ Db := sum_nonneg fun n _ => sum_nonneg fun j _ => hD j n
  have hUb0 : 0 ≤ Ub := sum_nonneg fun n _ => hU n
  have hYY : 0 ≤ YbV V M + 0 + Ub + Q * Db := by
    have := mul_nonneg hQ hDb0; linarith
  set A := ∑ n, Btop (RbV V mm M) (YbV V M + 0 + Ub + Q * Db) E.K0 (E.tr.rank n) with hA
  have hBt : ∀ n, 0 ≤ Btop (RbV V mm M) (YbV V M + 0 + Ub + Q * Db) E.K0 (E.tr.rank n) := fun n =>
    Btop_nonneg hRb hYY H.K0_nonneg _
  have hA0 : 0 ≤ A := sum_nonneg fun n _ => hBt n
  have b : ∀ j, BoxOK E (D j) U (RbV V mm M) (YbV V M + 0) Q Db Ub A := fun j =>
    { D_nonneg := hD j
      D_le := fun n => (single_le_sum (f := fun i => D i n) (fun i _ => hD i n) (mem_univ j)).trans
        (single_le_sum (f := fun n => ∑ i, D i n) (fun n _ => sum_nonneg fun i _ => hD i n) (mem_univ n))
      U_nonneg := hU
      U_le := fun n => single_le_sum (f := U) (fun n _ => hU n) (mem_univ n)
      top := fun n => single_le_sum (f := fun n => Btop (RbV V mm M) (YbV V M + 0 + Ub + Q * Db) E.K0
        (E.tr.rank n)) (fun n _ => hBt n) (mem_univ n) }
  set MM := ∑ _j : I, A with hMM
  have hMM0 : 0 ≤ MM := sum_nonneg fun _ _ => hA0
  set X : Set (Plan Nd × (Nd → ℝ)) := ZBox V MM ch ×ˢ Set.pi Set.univ fun _ : Nd => Set.Icc 0 Q with hX
  have l0 : LoanOK V lbar M mm 2 ψ (fun _ _ => 0) :=
    { nonneg := fun _ _ => le_rfl
      carry := fun j n => by
        have e : bef V.tr (fun _ : I => fun _ : Nd => (0 : ℝ)) j n = 0 := by
          unfold bef; rcases V.tr.par n with _ | i <;> rfl
        rw [e, mul_zero, mul_zero]
        exact mul_nonneg (lab_nonneg h j n) (low_pos h n).le }
  set nl : Plan Nd × (Nd → ℝ) → Nums Nd I := fun x => (nums V (hold ψ M) x.1, x.2) with hnl
  have hnum : ∀ {x}, x ∈ X → nl x ∈ NumQ Nd I ybar (RbV V mm M) (YbV V M + 0) Q := fun {x} hx => by
    refine ⟨?_, fun n => hx.2 n trivial⟩
    have := numsL_mem h hx.1 l0 le_rfl hmm hm (us := 0) (fun n => by simp) hy
    rwa [lift_zero] at this
  have cz : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) → ContinuousOn (fun x => f x.1) X :=
    fun hf => hf.comp continuousOn_fst fun x hx => hx.1
  have hnlc : ContinuousOn nl X :=
    ((nums_cont h).comp continuousOn_fst fun x hx => hx.1).prodMk continuousOn_snd
  set P : I → Plan Nd × (Nd → ℝ) → (Nd → ℝ) × (Nd → ℝ) := fun j x =>
    jb H (b j) hRb hYb hQ kp j (nl x) with hP
  have hPc : ∀ j, ContinuousOn (P j) X := fun j =>
    (jb_cont H (b j) hRb hYb hQ hδ hkp j).comp hnlc fun x hx => hnum hx
  set a : Plan Nd × (Nd → ℝ) → I → Nd → ℝ := fun x j => (P j x).1 with had
  set d : Plan Nd × (Nd → ℝ) → I → Nd → ℝ := fun x j => (P j x).2 with hdd
  have ha : ∀ j n, ContinuousOn (fun x => a x j n) X := fun j n =>
    continuousOn_pi.mp (hPc j).fst n
  have hdc : ∀ j n, ContinuousOn (fun x => d x j n) X := fun j n =>
    continuousOn_pi.mp (hPc j).snd n
  have hbest : ∀ x ∈ X, ∀ j, BestJ (fr V) (V.σ j) kp (D j) U (nums V (hold ψ M) x.1).1
      (nums V (hold ψ M) x.1).2 x.2 j (a x j, d x j) := fun x hx j =>
    jb_best H (b j) hRb hYb hQ hδ hkp (one_pos.trans (h.σ_gt_one j)) (h.σ_gt_one j).ne' rfl (hnum hx)
  have hain : ∀ j n, ContinuousOn (fun x => ain (fr V) j (a x j) n) X := fun j n => by
    unfold ain
    rcases (fr V).tr.par n with _ | m
    · exact continuousOn_const
    · exact ha j m
  have hbf : ∀ j n, ContinuousOn (fun x => bef (fr V).tr (fun _ : I => d x j) j n) X := fun j n => by
    unfold bef
    rcases (fr V).tr.par n with _ | m
    · exact continuousOn_const
    · exact hdc j m
  have hxc : ∀ n j, ContinuousOn (fun x => xN V (hold ψ M) x.1 (a x) n j) X := fun n j =>
    (hain j n).div (cz (kN_cont n)) fun x _ => (kN_pos h x.1 n).ne'
  have hvc : ∀ n j, ContinuousOn (fun x => vw V (hold ψ M) x.1 (a x) n j) X := fun n j =>
    continuousOn_const.sup (hxc n j)
  have hwc : ∀ n j, ContinuousOn (fun x => (V.rl n).weights (vw V (hold ψ M) x.1 (a x) n) j) X :=
    fun n j => (V.keep.cont h.weights_cont n j).comp_continuousOn (continuousOn_pi.mpr fun i => hvc n i)
  have hqc : ∀ n, ContinuousOn (fun x : Plan Nd × (Nd → ℝ) => x.2 n) X := fun n =>
    ((continuous_apply n).comp continuous_snd).continuousOn
  have hcF : ∀ j n, ContinuousOn (fun x => cF V (hold ψ M) x.1 x.2 (a x) (d x) j n) X := fun j n => by
    unfold cF
    simp only [ct_eq]
    exact ((((cz (continuousOn_pi.mp (nums_cont h).fst n)).mul (hain j n)).add
      (cz (continuousOn_pi.mp (continuousOn_pi.mp (nums_cont h).snd j) n))).add (hbf j n)).sub
      ((hqc n).mul (hdc j n)) |>.sub (ha j n)
  have hmc : ∀ j n, ContinuousOn (fun x => mG V (cF V (hold ψ M) x.1 x.2 (a x) (d x)) j n) X := fun j n =>
    continuousOn_const.mul ((hcF j n).rpow_const fun x hx => Or.inl ((hbest x hx j).2.2.1 n).ne')
  have hmi : ∀ k j, ContinuousOn (fun x => mInc V (hold ψ M) x.1 (a x) k j) X := fun k j => by
    have hmp := mpc_cont (MM := MM) h k
    exact ((hxc k j).mul (cz (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
      hmp).add ((continuousOn_const.mul hmp).sub continuousOn_const)))).add
        (continuousOn_const.mul (cz ((continuousOn_const.sub
          ((continuousOn_const.sub (zc k 2)).mul continuousOn_const)).mul hmp)))
  have hdI : ∀ n j, ContinuousOn (fun x => dIm V (hold ψ M) x.1 (a x)
      (mG V (cF V (hold ψ M) x.1 x.2 (a x) (d x))) n j) X := fun n j => by
    unfold dIm
    refine ((hmc j n).mul (hxc n j)).neg.add (continuousOn_finsetSum _ fun k _ => ?_)
    by_cases hk : V.tr.par k = some n
    · simp only [ite_eq_left hk]
      exact ((hmc j k).mul (hmi k j)).div_const _
    · simp only [ite_eq_right hk]
      exact continuousOn_const
  set st : Plan Nd × (Nd → ℝ) → Plan Nd × (Nd → ℝ) := fun x =>
    (fun n => ![∑ j, a x j n, capOut V (hold ψ M) x.1 n,
      clamp (V.lo n) (V.hi n) (x.1 n 2 + ∑ j, (V.rl n).weights (vw V (hold ψ M) x.1 (a x) n) j
        * sg N (V.lab j n - xN V (hold ψ M) x.1 (a x) n j)),
      clamp 0 1 (x.1 n 3 + ∑ j, (V.rl n).weights (vw V (hold ψ M) x.1 (a x) n) j
        * sg N (dIm V (hold ψ M) x.1 (a x) (mG V (cF V (hold ψ M) x.1 x.2 (a x) (d x))) n j))],
     fun n => clamp 0 Q (x.2 n + ∑ j, d x j n)) with hst
  have hcl : ∀ lo hi : ℝ, Continuous (clamp lo hi) := fun lo hi =>
    continuous_const.max (continuous_const.min continuous_id)
  have hstc : ContinuousOn st X := by
    refine (continuousOn_pi.mpr fun n => continuousOn_pi.mpr fun i => ?_).prodMk
      (continuousOn_pi.mpr fun n => (hcl _ _).comp_continuousOn ((hqc n).add
        (continuousOn_finsetSum _ fun j _ => hdc j n)))
    fin_cases i
    · exact continuousOn_finsetSum _ fun j _ => ha j n
    · exact cz (capOut_cont h n)
    · exact (hcl _ _).comp_continuousOn ((cz (zc n 2)).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (continuousOn_const.sub (hxc n j)))))
    · exact (hcl _ _).comp_continuousOn ((cz (zc n 3)).add (continuousOn_finsetSum _ fun j _ =>
        (hwc n j).mul ((sg_cont N).comp_continuousOn (hdI n j))))
  have hmaps : ∀ x ∈ X, st x ∈ X := fun x hx => by
    refine ⟨fun n => ⟨⟨sum_nonneg fun j _ => ((hbest x hx j).1 n).1, sum_le_sum fun j _ =>
      (jb_mem H (b j) hRb hYb hQ kp j (nl x)).2.1 n⟩, capOut_mem h hx.1 n,
      clamp_mem (V.keep.lo_le h.tlo_le n) _, clamp_mem zero_le_one _⟩, fun n _ => clamp_mem hQ _⟩
  have hcomp : IsCompact X := by
    refine IsCompact.prod ?_ (isCompact_univ_pi fun _ => isCompact_Icc)
    rw [zbox_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hconv : Convex ℝ X := by
    refine Convex.prod ?_ (convex_pi fun _ _ => convex_Icc _ _)
    rw [zbox_eq]; exact convex_pi fun _ _ => convex_pi fun _ _ => convex_Icc _ _
  have hne : X.Nonempty := ⟨(fun n => ![0, V.cl n, V.lo n, 0], fun _ => 0), fun n =>
    ⟨⟨le_rfl, hMM0⟩, ⟨le_rfl, h.cl_le n⟩, ⟨le_rfl, V.keep.lo_le h.tlo_le n⟩, le_rfl, zero_le_one⟩,
    fun n _ => ⟨le_rfl, hQ⟩⟩
  obtain ⟨x, hx⟩ := FixedPointToolkit.brouwer_interface X hconv hcomp hne
    ⟨fun x => ⟨st x, hmaps x x.2⟩, (continuousOn_iff_continuous_domRestrict.mp hstc).subtype_mk _⟩
  have hx' : st x = x := congrArg Subtype.val hx
  obtain ⟨⟨z, q⟩, hzq⟩ := x
  have e1 : ∀ n i, (st (z, q)).1 n i = z n i := fun n i => by rw [hx']
  have e2 : ∀ n, (st (z, q)).2 n = q n := fun n => by rw [hx']
  refine ⟨MM, z, q, a (z, q), d (z, q), hzq.1,
    { best := hbest _ hzq
      price := fun n => hzq.2 n trivial
      clear := fun n => (e1 n 0).symm
      loans := fun n => ?_
      build := fun n => (e1 n 1).symm
      split := fun n => (e1 n 2).symm
      invest := fun n => (e1 n 3).symm }⟩
  rcases hDU n with hop | ⟨h0, h1⟩
  · exact price_clears h.σ_gt_one (fun j n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)) hkp hδ1
      (fun n => (ret_mem h hzq.1 hmm hm n).1) hD hU (hbest _ hzq) hop (hzq.2 n trivial) (e2 n).symm
  · refine sum_eq_zero fun j _ => ?_
    have := (hbest _ hzq j).2.1 n
    rw [h0, h1] at this
    linarith [this.1, this.2]

/-! ## Capital stays in the band -/

omit [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] in
/-- Only the household's own income matters for its best plan. -/
theorem bestN_congr {T : TreeEcon Nd I} {σ : ℝ} {r : Nd → ℝ} {y y' : I → Nd → ℝ} {j : I} {p : Nd → ℝ}
    (h : BestN T σ r y j p) (hy : ∀ n, y j n = y' j n) : BestN T σ r y' j p := by
  have e : ∀ b, cN T r y' j b = cN T r y j b := fun b => by funext n; unfold cN; rw [hy]
  unfold BestN uN at h ⊢
  simp only [e]
  exact h

/-- **Capital stays in the band of the core (PROVED)** when loans are small. What one gets from a loan another
gives, so all goods conditions are those of the core. -/
theorem loans_range [DecidableEq Nd] {q g m : ℝ} {k : ℕ} {D : I → Nd → ℝ} {U : Nd → ℝ} {kp : ℝ} {N : ℕ}
    (b : Base V.toVData lbar) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g) (hg1 : 2 * g ≤ 1 - V.P.δ)
    (e : FamEdges (half (full V.toVData)) ((1 - V.topUp) * (V.prod.α - V.thi * lbar)) (V.prod.ω - (1 - V.tlo) * lbar)
      ((q * g ^ k) ^ V.prod.g) (g ^ k) m M)
    (hmK : m ≤ V.P.K0) (h : VHypT V lbar M ch (fun _ => m * g ^ k))
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hroot : q * V.prod.D (m * g ^ k) ≤ capTot V.P)
    (hcl : ∀ n, q * V.prod.D (m * g ^ k) ≤ V.cl n)
    (hshut : ∀ n, V.kap n = 0 → U n = 0 ∧ ∀ j, D j n = 0)
    (hD : ∀ j n, 0 ≤ D j n)
    (hdue : ∀ j n i, 2 * (D j n / (1 - V.P.δ)) ≤ V.lab j i * V.prod.top (m * g ^ k))
    {z : Plan Nd} {p : Nd → ℝ} {a d : I → Nd → ℝ} {MM : ℝ} (hz : z ∈ ZBox V MM ch)
    (hpay : ∀ j n, 4 * bef V.tr D j n ≤ (nums V (hold (fun _ => m * g ^ k) M) z).2 j n)
    (hv : FixT V (hold (fun _ => m * g ^ k) M) z p a d D U kp N) :
    ∀ n, Inner V n → m * g ^ k ≤ z n 0 ∧ z n 0 ≤ M := by
  have hd : 0 < 1 - V.P.δ := by linarith [b.δ_lt_one]
  have hT := top_pos' b.mreg (mul_pos e.m_pos (pow_pos hg k))
  have hbf0 : ∀ j n, V.kap n = 0 → d j n = 0 := fun j n hn => by
    obtain ⟨h1, h2⟩ := hshut n hn
    have := (hv.best j).2.1 n
    rw [h1, h2] at this
    linarith [this.1, this.2]
  have hbefle : ∀ j n, -bef V.tr d j n ≤ bef V.tr D j n := fun j n => by
    unfold bef
    rcases V.tr.par n with _ | i
    · simp
    · linarith [((hv.best j).2.1 i).1]
  intro n hn
  rw [hv.clear]
  refine votesL_range_pay b hq hq1 hg hg1 e hmK h hrow hsum hroot hcl (s := fun _ _ => 0)
    ⟨fun _ _ => le_rfl, fun j n _ _ => ?_⟩ (fun n => ?_) (fun n => ?_) (fun j n i => ?_) hz (fun n => ?_)
    (pay := fun j n => bef V.tr d j n - p n * d j n) (x := 1 / 4) (fun n => ?_) (by norm_num) (fun j n h0 => ?_)
    (fun j n c h0 hc => ?_) (fun j => ?_) n hn
  · unfold bef; rcases V.tr.par n with _ | i <;> simp
  · simpa using (mul_pos e.m_pos (pow_pos hg k)).le
  · simpa using hT.le
  · exact mul_nonneg (lab_nonneg h j i) hT.le
  · rw [hv.clear]
    exact (max_eq_right (sum_nonneg fun j _ => ((hv.best j).1 n).1)).symm
  · rw [sum_sub_distrib, ← mul_sum, hv.loans, mul_zero, sub_zero]
    unfold bef
    rcases V.tr.par n with _ | i
    · exact sum_const_zero
    · exact hv.loans i
  · have h1 := hbefle j n
    have h2 := hpay j n
    simp only [hbf0 j n h0, mul_zero, sub_zero]
    linarith
  · have h1 : bef V.tr d j c = 0 := by rw [bef_child hc]; exact hbf0 j n h0
    have h2 := hdue j c n
    have h3 : -(p c * d j c) ≤ D j c / (1 - V.P.δ) := by
      have g1 := ((hv.best j).2.1 c).1
      have g3 : -D j c ≤ d j c := g1
      have g4 := mul_le_mul_of_nonneg_left (show -d j c ≤ D j c by linarith) (hv.price c).1
      have g5 := mul_le_mul_of_nonneg_right (hv.price c).2 (hD j c)
      rw [one_div_mul_eq_div] at g5
      linarith
    rw [h1]
    linarith
  · have h1 := claims_best (hv.best j)
    rw [lift_zero]
    simp only [add_zero]
    exact bestN_congr h1 fun n => by
      show (nums V _ z).2 j n + bef V.tr d j n - p n * d j n = _
      ring

/-- **When capital stays in the band, the reading changes nothing (PROVED).** -/
theorem fixT_plain {z : Plan Nd} {q : Nd → ℝ} {a d D : I → Nd → ℝ} {U : Nd → ℝ} {kp : ℝ} {N : ℕ}
    (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) (hv : FixT V (hold ψ M) z q a d D U kp N) :
    FixT V plain z q a d D U kp N := by
  have hk := kN_plain (V := V) hr
  have hs := spN_plain (V := V) hr
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [hs]
  have hn : nums V (hold ψ M) z = nums V plain z := CompleteLoopVoteTreeBounds.nums_plain (V := V) hr
  have hc : capOut V (hold ψ M) z = capOut V plain z := by funext n; unfold capOut; rw [hi]
  have hx : xN V (hold ψ M) z a = xN V plain z a := by funext n j; unfold xN; rw [hk]
  have hw : vw V (hold ψ M) z a = vw V plain z a := by funext n j; unfold vw; rw [hx]
  have hmp : CompleteLoopVoteTree.mpc V (hold ψ M) z = CompleteLoopVoteTree.mpc V plain z := by
    funext k; unfold CompleteLoopVoteTree.mpc; rw [hk]
  have hmi : mInc V (hold ψ M) z a = mInc V plain z a := by funext k j; unfold mInc; rw [hx, hmp]
  have hcF : cF V (hold ψ M) z q a d = cF V plain z q a d := by funext j n; unfold cF; rw [hn]
  have hdI : ∀ m, dIm V (hold ψ M) z a m = dIm V plain z a m := fun m => by
    funext n j; unfold dIm; rw [hx, hmi]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  rw [hn] at h1
  rw [hc] at h5
  rw [hw, hx] at h6
  rw [hw, hcF, hdI] at h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-! ## From primitives -/

/-- **What the limits on loans have to meet.** What `j` may owe is at most `ε` times its least labour. No loan is
made while financing is shut, and none at a last date. -/
structure SmallDue (V : VTree Nd I κ J) (ε : ℝ) (D : I → Nd → ℝ) (U : Nd → ℝ) : Prop where
  nonneg : ∀ j n, 0 ≤ D j n
  top : ∀ n, 0 ≤ U n
  small : ∀ j n, D j n ≤ ε * (V.lq * V.ℓ j)
  shut : ∀ n, (V.kap n = 0 ∨ ¬ Inner V n) → U n = 0 ∧ ∀ j, D j n = 0

end CompleteLoopFixedTree

namespace CompleteLoopFixedTree

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma CompleteLoopVoteTreeRange
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopFixedHouse

universe w

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Loans with a fixed payment on every finite tree, from primitives (PROVED).** One band for capital and one
`ε > 0` serve every finite tree and all limits up to `ε` times a household's labour. They also serve every
dislike `kp` of loans, every smoothing `N` and every small part `e` of labour that is shared alike. Returns and
pay have bounds that name no tree. -/
theorem fixed_on_every_tree [Nonempty I] {D0 : VData I κ J} {lbar : ℝ} (b : VoteBase D0 lbar) (k : ℕ) :
    ∃ m0 M c ch ε R wl, 0 < m0 ∧ m0 ≤ D0.P.K0 ∧ D0.P.K0 ≤ M ∧ 0 < c ∧ 0 < ε ∧ 0 < wl ∧ 4 * ε ≤ wl ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] [Nonempty Nd] (V : VTree Nd I κ J), V.toVData = D0 →
        V.cl = (fun _ => c) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        VHypT V lbar M ch (fun _ => m0) ∧ ∀ D U, SmallDue V ε D U → ∀ kp, 0 < kp → ∀ (N : ℕ) (e : ℝ)
          (h0 : 0 < e) (h1 : e ≤ 1 / 2), ∃ z q a d, FixT (mix V e h0 h1) plain z q a d D U kp N ∧
            (∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∃ MM, z ∈ ZBox V MM ch) ∧
            ∀ n, (1 - V.P.δ ≤ (nums (mix V e h0 h1) plain z).1 n ∧ (nums (mix V e h0 h1) plain z).1 n ≤ R) ∧
              ∀ j, V.lq * V.ℓ j * wl ≤ (nums (mix V e h0 h1) plain z).2 j n := by
  obtain ⟨q, m, M, c, ch, hq0, hq1, h3, h4, h5, ed, hc0, hcT, hcq, hyp⟩ := band_data.{w} b k
  have hd : 0 < 1 - D0.P.δ := by linarith [b.δ_lt_one]
  set g := (1 - D0.P.δ) / 2 with hgd
  have hg : 0 < g := by rw [hgd]; linarith
  have hg1 : g ≤ 1 := by rw [hgd]; linarith [b.δ_pos]
  have hs := pow_pos hg k
  have hw : 0 < D0.prod.ω - (1 - D0.tlo) * lbar := by linarith [b.wage_ok]
  set m0 := m * g ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ D0.P.K0 := (mul_le_of_le_one_right h3.le (pow_le_one₀ hg.le hg1)).trans h4
  have hT := top_pos' b.mreg hm
  set F := (D0.prod.ω - (1 - D0.tlo) * lbar) * D0.prod.Y c m0 with hFd
  have hF : 0 < F := mul_pos hw (b.mreg.Y_pos hc0 hm)
  set ε := min (F / 8) ((1 - D0.P.δ) * D0.prod.top m0 / 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε1 : ε ≤ F / 8 := min_le_left _ _
  have hε2 : ε ≤ (1 - D0.P.δ) * D0.prod.top m0 / 4 := min_le_right _ _
  refine ⟨m0, M, c, ch, ε, (D0.prod.α + D0.prod.γ) * D0.prod.top M / m0 + 1, F / 2, hm, hmK, h5, hc0, hε0,
    half_pos hF, by linarith, fun Nd _ _ _ V hV hcl t => ?_⟩
  subst hV
  have h : VHypT V lbar M ch (fun _ => m0) := hyp Nd V rfl hcl t
  refine ⟨h, fun D U sd kp hkp N e h0 h1 => ?_⟩
  obtain ⟨h', hℓ'⟩ := mix_hyp h h0 h1
  set V' := mix V e h0 h1 with hV'
  have hlq := V.keep.lq_pos
  have hkF : ∀ n, m0 ≤ kFl V' (fun _ => m0) n := fun n => by
    unfold kFl
    rcases V'.tr.par n with _ | i
    · exact hmK
    · exact le_rfl
  have hcF : ∀ n, c ≤ cFl V' n := fun n => by
    unfold cFl
    rcases V'.tr.par n with _ | i
    · exact hcT
    · exact (congrFun hcl i).ge
  have hlab : ∀ j n, V.lq * V.ℓ j / 2 ≤ V'.lab j n := fun j n => by
    show _ ≤ (1 - e) * V.lab j n + e / Fintype.card I
    have g1 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - e by linarith) (lab_nonneg h j n)
    have g2 := V.keep.lab_low j n
    have g3 : 0 ≤ e / Fintype.card I := by positivity
    linarith
  have hy : ∀ {z MM}, z ∈ ZBox V' MM ch → ∀ j n,
      V.lq * V.ℓ j * (F / 2) ≤ (nums V' (hold (fun _ => m0) M) z).2 j n := fun hz j n => by
    have g1 : F ≤ (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V' n) (kFl V' (fun _ => m0) n) :=
      mul_le_mul_of_nonneg_left (b.mreg.Y_mono hc0 (hcF n) hm (hkF n)) hw.le
    have g2 := g1.trans (wage_low h' hz n)
    have g3 := mul_le_mul (hlab j n) g2 hF.le (lab_nonneg h' j n)
    calc _ = V.lq * V.ℓ j / 2 * F := by ring
      _ ≤ _ := g3
  have hℓ0 : ∀ j, 0 ≤ V.lq * V.ℓ j := fun j => mul_nonneg hlq.le (b.ℓ_nonneg j)
  obtain ⟨MM, z, p, a, d, hz, hv⟩ := fixed_point_loans h' hℓ' b.δ_lt_one hm hkF sd.nonneg sd.top
    (fun n => by
      by_cases hk : V.kap n = 0
      · exact Or.inr (sd.shut n (Or.inl hk))
      · exact Or.inl hk) hkp N
  have b' : Base V'.toVData lbar :=
    { b.toBase with
      ℓ_nonneg := h'.ℓ_nonneg
      ℓ_sum := h'.ℓ_sum }
  have ed' : CompleteLoopNodeRange.FamEdges (half (full V'.toVData)) ((1 - V'.topUp) * (V'.prod.α - V'.thi * lbar))
      (V'.prod.ω - (1 - V'.tlo) * lbar) ((q * g ^ k) ^ V'.prod.g) (g ^ k) m M :=
    { m_pos := ed.m_pos
      m_le := ed.m_le
      le_M := ed.le_M
      top := ed.top
      drift := ed.drift
      hold_own := ed.hold_own
      hold_wage := ed.hold_wage }
  have hr := loans_range (V := V') b' hq0 hq1 hg (by rw [hgd]; show _ ≤ 1 - V.P.δ; linarith) ed' h4 h' t.rows
    t.pr_sum (hcq ▸ hcT) (fun n => hcq.ge.trans (congrFun hcl n).ge)
    (fun n hn => sd.shut n (Or.inl hn)) sd.nonneg
    (fun j n i => by
      have g1 := mul_le_mul_of_nonneg_right hε2 (hℓ0 j)
      have g2 := mul_le_mul_of_nonneg_right (hlab j i) hT.le
      have g3 : D j n / (1 - V.P.δ) ≤ V.prod.top m0 / 4 * (V.lq * V.ℓ j) := by
        rw [div_le_iff₀ hd]
        linarith [sd.small j n]
      show 2 * (D j n / (1 - V.P.δ)) ≤ V'.lab j i * V.prod.top m0
      linarith)
    hz (fun j n => by
      have g1 : bef V.tr D j n ≤ ε * (V.lq * V.ℓ j) := by
        unfold bef
        rcases V.tr.par n with _ | i
        · exact mul_nonneg hε0.le (hℓ0 j)
        · exact sd.small j i
      have g2 := mul_le_mul_of_nonneg_right hε1 (hℓ0 j)
      have g3 := hy hz j n
      show 4 * bef V.tr D j n ≤ _
      linarith) hv
  refine ⟨z, p, a, d, fixT_plain hr hv, hr, ⟨MM, hz⟩, fun n => ?_⟩
  rw [← CompleteLoopVoteTreeBounds.nums_plain (V := V') hr]
  exact ⟨ret_mem h' hz hm hkF n, fun j => hy hz j n⟩

end CompleteLoopFixedTree

#print axioms CompleteLoopFixedTree.price_clears
#print axioms CompleteLoopFixedTree.fixed_point_loans
#print axioms CompleteLoopFixedTree.bestN_congr
#print axioms CompleteLoopFixedTree.loans_range
#print axioms CompleteLoopFixedTree.fixT_plain
#print axioms CompleteLoopFixedTree.fixed_on_every_tree
