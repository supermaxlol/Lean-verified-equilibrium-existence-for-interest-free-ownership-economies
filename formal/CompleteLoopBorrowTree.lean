/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowFloor
import CompleteLoopVoteTreeOwners

/-!
# An equilibrium with loans on every finite tree

The economy of `CompleteLoopVoteTree`, with one change: a household may owe claims, up to a limit
`s j n` at each node. Claims less debts add up to capital. Who owes has no votes from claims.

A plan is counted from the limit: `p = a + s`. Then `p` is never below zero, and it is a plan of the
core's household with another income (`CompleteLoopBorrowFloor.lift`). So everything that is proved
about the core's household is used as it stands.

## PROVED

- `zero_is_core`: with the limit zero the equilibrium is the core's, `CompleteLoopVoteTree.VoteEq`.
- `heldL_exists`: an equilibrium when capital is read in a band.
- `votesL_range`: capital never leaves the band, by `CompleteLoopBorrowFloor.loan_range`.
- `loans_on_every_tree`: for every economy of the core, one band for capital and then one `ε > 0`
  serve every finite tree with at most `k` closures in a row and all limits up to `ε` times a
  household's least labour. On each there is a vote equilibrium.

## NEGATIVE

- `last_date_NEGATIVE`: drop only that nobody owes out of a last date. Then everybody owes there as
  much as it may, and capital carried out is below zero.

## Limits

- The tree is finite. With no last date: `CompleteLoopBorrowForever`.
- While financing is shut a limit wears down as capital does. This is assumed (`Lims.shut`).
- `ε` exists and is not computed. Uniqueness is not claimed.
-/

namespace CompleteLoopBorrowTree

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteBallot CompleteLoopRationed CrraGeneralSigma
open CompleteLoopTreeRange (flat flat_cont flat_mono flat_sconc flat_eq flat_le exists_low
  exists_pos_le Btop_nonneg)
open CompleteLoopBorrowFloor

universe w

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The economy with loans -/

section Defs

variable (V : VTree Nd I κ J) (s : I → Nd → ℝ) (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (a : I → Nd → ℝ)

/-- The core's households, with the utility of the core. -/
noncomputable abbrev fr : TreeEcon Nd I := frame V fun j => crraUtility (V.σ j)

/-- Shares of claims that count in a vote. Who owes has none. -/
noncomputable def vw (n : Nd) (j : I) : ℝ := max 0 (xN V ρ z a n j)

variable [Fintype Nd]

/-- **A plan is best among those that owe no more than the limit.** `a` counts claims, and a
debt is a negative number of claims. Counted from the limit it is a plan of the core. -/
def BestL (r : Nd → ℝ) (y : I → Nd → ℝ) (j : I) : Prop :=
  BestN (fr V) (V.σ j) r (lift V.tr s r y) j fun n => a j n + s j n

/-- A household gains when its incomes become `y'`, among plans that keep the limit. -/
def GainsL (j : I) (n : Nd) (r : Nd → ℝ) (y y' : I → Nd → ℝ) : Prop :=
  Gains V (fun j n => a j n + s j n) j n r (lift V.tr s r y) (lift V.tr s r y')

/-- **A coalition carries a change** when it is decisive, by the claims its members hold,
and every member gains. -/
def MovesL (n : Nd) (y' : I → Nd → ℝ) : Prop :=
  ∃ G : Finset I, VotingPower.Decisive ((V.rl n).weights (vw V ρ z a n)) (V.rl n).quota G ∧
    ∀ i ∈ G, GainsL V s a i n (nums V ρ z).1 (nums V ρ z).2 y'

/-- **A vote equilibrium in which households may owe up to `s`.** All but the plans' limit and
the weight of who owes is `CompleteLoopVoteTree.VoteEq`. -/
structure VoteEqL : Prop where
  best : ∀ j, BestL V s a (nums V ρ z).1 (nums V ρ z).2 j
  /-- capital carried out is all claims, debts taken off -/
  clear : ∀ n, z n 0 = ∑ j, a j n
  build : ∀ n, z n 1 = capOut V ρ z n
  split_mem : ∀ n, z n 2 ∈ Set.Icc (V.lo n) (V.hi n)
  share_mem : ∀ n, z n 3 ∈ Set.Icc (0 : ℝ) 1
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (V.lo n) (V.hi n), ¬ MovesL V s ρ z a n (ySplit V ρ z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesL V s ρ z a n (yInv V ρ z a n θ)

/-- The ballots through their slopes, with the weights of claims held. -/
structure SlopesL : Prop where
  split_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (vw V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dSplit V ρ z a n i) → z n 2 = V.hi n
  split_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (vw V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, dSplit V ρ z a n i < 0) → z n 2 = V.lo n
  invest_up : ∀ n G, VotingPower.Decisive ((V.rl n).weights (vw V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, 0 < dInv V ρ z a n i) → z n 3 = 1
  invest_down : ∀ n G, VotingPower.Decisive ((V.rl n).weights (vw V ρ z a n)) (V.rl n).quota G →
    (∀ i ∈ G, dInv V ρ z a n i < 0) → z n 3 = 0

end Defs

section Zero

variable [Fintype Nd] {V : VTree Nd I κ J} {ρ : Nd → ℝ → ℝ} {z : Plan Nd} {a : I → Nd → ℝ}

omit [DecidableEq I] [Fintype I] [Fintype Nd] in
theorem lift_zero {tr : CompleteLoopTree.Tree Nd} {r : Nd → ℝ} {y : I → Nd → ℝ} :
    lift tr (fun _ _ => 0) r y = y := by
  funext j n
  unfold lift bef
  rcases tr.par n with _ | i <;> simp

/-- **With limit zero this is the core (PROVED).** The two equilibria are the same. -/
theorem zero_is_core (hP : 0 < V.P.K0) (hx : ∀ j, 0 ≤ V.x0 j) (hk : ∀ n, 0 < kN V ρ z n) :
    VoteEqL V (fun _ _ => 0) ρ z a ↔ VoteEq V ρ z a := by
  have hv : (∀ j n, 0 ≤ a j n) → vw V ρ z a = xN V ρ z a := fun ha => by
    funext n j
    refine max_eq_right (div_nonneg ?_ (hk n).le)
    show 0 ≤ (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m)
    rcases V.tr.par n with _ | m
    · exact mul_nonneg (hx j) hP.le
    · exact ha j m
  have hb : ∀ j, BestL V (fun _ _ => 0) a (nums V ρ z).1 (nums V ρ z).2 j ↔
      BestN (fr V) (V.σ j) (nums V ρ z).1 (nums V ρ z).2 j (a j) := fun j => by
    unfold BestL; rw [lift_zero]; simp only [add_zero]
  have hm : (∀ j n, 0 ≤ a j n) → ∀ n y', MovesL V (fun _ _ => 0) ρ z a n y' ↔ Moves V ρ z a n y' :=
    fun ha n y' => by
    unfold MovesL Moves GainsL
    rw [hv ha, lift_zero, lift_zero]; simp only [add_zero]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have h1' := fun j => (hb j).mp (h1 j)
    have ha : ∀ j n, 0 ≤ a j n := fun j n => ((h1' j).1 n).1
    exact ⟨h1', h2, h3, h4, h5, fun n τ hτ h => h6 n τ hτ ((hm ha _ _).mpr h),
      fun n τ hτ h => h7 n τ hτ ((hm ha _ _).mpr h)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have ha : ∀ j n, 0 ≤ a j n := fun j n => ((h1 j).1 n).1
    exact ⟨fun j => (hb j).mpr (h1 j), h2, h3, h4, h5,
      fun n τ hτ h => h6 n τ hτ ((hm ha _ _).mp h), fun n τ hτ h => h7 n τ hτ ((hm ha _ _).mp h)⟩

end Zero

/-! ## Facts of any plan within the limit -/

section Facts

variable {V : VTree Nd I κ J} {s : I → Nd → ℝ} {a : I → Nd → ℝ}

omit [DecidableEq I] [Fintype I] in
/-- Claims brought in, counted from the limit. -/
theorem ain_lift {T : TreeEcon Nd I} (j : I) (n : Nd) :
    ain T j (fun n => a j n + s j n) n = ain T j (a j) n + bef T.tr s j n := by
  unfold ain bef
  rcases T.tr.par n with _ | i <;> simp

omit [DecidableEq I] [Fintype I] in
/-- What a household consumes does not depend on how its claims are counted. -/
theorem cN_lift {T : TreeEcon Nd I} {r : Nd → ℝ} {y : I → Nd → ℝ} (j : I) (n : Nd) :
    cN T r (lift T.tr s r y) j (fun n => a j n + s j n) n = cN T r y j (a j) n := by
  unfold cN lift; rw [ain_lift]; ring

theorem cN_liftV {r : Nd → ℝ} {y : I → Nd → ℝ} (j : I) (n : Nd) :
    cN (fr V) r (lift V.tr s r y) j (fun n => a j n + s j n) n = cN (fr V) r y j (a j) n :=
  cN_lift (T := fr V) j n

/-- **What loans may be, for the numbers at hand.** The most that can be owed for the return on
the old limit is a part `1/F` of the least income from work. `mm` is a floor for capital. -/
structure LoanOK (V : VTree Nd I κ J) (lbar M mm F : ℝ) (ψ : Nd → ℝ) (s : I → Nd → ℝ) : Prop where
  nonneg : ∀ j n, 0 ≤ s j n
  carry : ∀ j n, F * (RbV V mm M * bef V.tr s j n) ≤ V.lab j n
    * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n))

theorem LoanOK.bef_nonneg {lbar M mm F : ℝ} {ψ : Nd → ℝ} (l : LoanOK V lbar M mm F ψ s)
    (j : I) (n : Nd) : 0 ≤ bef V.tr s j n := by
  unfold bef
  rcases V.tr.par n with _ | i
  · exact le_rfl
  · exact l.nonneg j i

variable [Fintype Nd] {lbar M ch MM mm F : ℝ} {ψ : Nd → ℝ}
  (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
include h

omit [Fintype Nd] in
theorem low_pos (n : Nd) :
    0 < (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n) :=
  mul_pos (sub_pos.mpr h.wage_ok) (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n))

include hz

omit [Fintype Nd] in
theorem wage_low (n : Nd) : (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)
    ≤ wgN V (hold ψ M) z n :=
  mul_le_mul (split_pos h hz n).2.1
    (h.mreg.Y_mono (cFl_pos h n) (cap_mem h hz n).1 (kFl_pos h n) (kN_mem h z n).1)
    (h.mreg.Y_pos (cFl_pos h n) (kFl_pos h n)).le (split_pos h hz n).2.2.2.le

omit [Fintype Nd] in
theorem ret_mem (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) (n : Nd) :
    1 - V.P.δ ≤ (nums V (hold ψ M) z).1 n ∧ (nums V (hold ψ M) z).1 n ≤ RbV V mm M := by
  constructor
  · have hK := kN_pos h z n
    show _ ≤ capI V (hold ψ M) z n / kN V (hold ψ M) z n
    rw [le_div_iff₀ hK]
    have h2 := pay_pos h hz n (hz n).2.2.2
    unfold capI iN
    linarith
  · -- the bound does not use the least income
    have hK := kN_pos h z n
    have hKm := (hm n).trans (kN_mem h z n).1
    show capI V (hold ψ M) z n / kN V (hold ψ M) z n ≤ _
    have ht := top_pos h
    have hαγ : 0 < V.prod.α + V.prod.γ := add_pos h.mreg.α_pos h.mreg.γ_pos
    have h1 : capI V (hold ψ M) z n
        ≤ (V.prod.α + V.prod.γ) * V.prod.top M + kN V (hold ψ M) z n := by
      have h2 := (rnN_bounds h hz n).2
      have h3 := (spN_bounds h hz n (hz n).2.2.2).1
      have h4 := mul_nonneg h.δ_nonneg hK.le
      have h5 := mul_nonneg (mul_nonneg (h.tlo_nonneg.trans ((V.keep.lo_ge n).trans
        (hz n).2.2.1.1)) (h.lam_nonneg n)) (yN_pos h hz n).le
      have h6 := mul_le_mul_of_nonneg_left (yN_le_top h hz n) hαγ.le
      unfold capI iN
      linarith
    rw [div_le_iff₀ hK]
    refine h1.trans ?_
    unfold RbV
    rw [add_mul (_ / mm), one_mul]
    refine add_le_add ?_ le_rfl
    rw [div_mul_eq_mul_div, le_div_iff₀ hmm]
    exact mul_le_mul_of_nonneg_left hKm (mul_pos hαγ ht).le

omit [Fintype Nd] in
/-- **Income after the return on the limit is still positive (PROVED).** -/
theorem lift_low (l : LoanOK V lbar M mm F ψ s) (hF : 2 ≤ F) (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n) (j : I) (n : Nd) :
    V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) / 2 + s j n
      ≤ lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j n := by
  have h0 := l.bef_nonneg j n
  have h1 := mul_le_mul_of_nonneg_right (ret_mem h hz hmm hm n).2 h0
  have h2 := l.carry j n
  have h3 := mul_le_mul_of_nonneg_right hF (mul_nonneg (RbV_nonneg h hmm) h0)
  have h4 : _ ≤ (nums V (hold ψ M) z).2 j n :=
    mul_le_mul_of_nonneg_left (wage_low h hz n) (lab_nonneg h j n)
  unfold lift
  linarith

omit [Fintype Nd] in
/-- **The numbers counted from the limit stay in one range (PROVED).** -/
theorem numsL_mem (l : LoanOK V lbar M mm F ψ s) (hF : 2 ≤ F) (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n) {ybar us : ℝ} (hus : ∀ n, ∑ j, s j n ≤ us)
    (hy : ∀ j n, ybar ≤ V.lab j n
      * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) / 2) :
    ((nums V (hold ψ M) z).1, lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2)
      ∈ Num Nd I ybar (RbV V mm M) (YbV V M + us) := by
  refine ⟨fun n => ⟨(sub_nonneg.mpr h.reg.δ_le_one).trans (ret_mem h hz hmm hm n).1,
    (ret_mem h hz hmm hm n).2⟩, fun j n => ?_, fun n => ?_⟩
  · have := lift_low h hz l hF hmm hm j n
    linarith [hy j n, l.nonneg j n]
  · have h1 : ∑ j, (nums V (hold ψ M) z).2 j n ≤ YbV V M :=
      (nums_mem (ybar := 0) h hmm hm (fun j n => mul_nonneg (lab_nonneg h j n) (low_pos h n).le)
        hz).2.2 n
    show ∑ j, (_ - _ + _) ≤ _
    rw [sum_add_distrib, sum_sub_distrib]
    have h2 : 0 ≤ ∑ j, (nums V (hold ψ M) z).1 n * bef V.tr s j n := sum_nonneg fun j _ =>
      mul_nonneg ((sub_nonneg.mpr h.reg.δ_le_one).trans (ret_mem h hz hmm hm n).1) (l.bef_nonneg j n)
    linarith [hus n]

omit [Fintype Nd] in
/-- What a household gets from one more unit of output is not negative, also when it owes. -/
theorem coef_nonneg {a : I → Nd → ℝ} (l : LoanOK V lbar M mm F ψ s) (hF : 2 ≤ F) (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n) (j : I) (k : Nd)
    (ho : -bef V.tr s j k ≤ ain (fr V) j (a j) k) :
    0 ≤ xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
      + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k) := by
  have hK := kN_pos h z k
  have hKm := (hm k).trans (kN_mem h z k).1
  have hα := (split_pos h hz k).2.2.1
  have hγ := h.mreg.γ_pos
  have hc : 0 ≤ (V.prod.α - z k 2 * V.lam k) + V.prod.γ := by linarith
  have hcle : (V.prod.α - z k 2 * V.lam k) + V.prod.γ ≤ V.prod.α + V.prod.γ := by
    have := mul_nonneg (h.tlo_nonneg.trans ((V.keep.lo_ge k).trans (hz k).2.2.1.1)) (h.lam_nonneg k)
    linarith
  have h0 := l.bef_nonneg j k
  have ht := top_pos h
  have hw := sub_pos.mpr h.wage_ok
  have hl := lab_nonneg h j k
  -- the debt as a share of capital
  have h1 : -(bef V.tr s j k / mm) ≤ xN V (hold ψ M) z a k j := by
    show _ ≤ ain (fr V) j (a j) k / _
    rw [neg_le_iff_add_nonneg, ← sub_neg_eq_add, sub_nonneg, neg_le, ← neg_div]
    refine (div_le_div_of_nonneg_right (show -ain (fr V) j (a j) k ≤ bef V.tr s j k by
      linarith) hK.le).trans (div_le_div_of_nonneg_left h0 hmm hKm)
  -- and wages carry it
  have h2 : bef V.tr s j k / mm * (V.prod.α + V.prod.γ) * V.prod.top M
      ≤ V.lab j k * (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.top M := by
    have h3 := l.carry j k
    have h4 : V.prod.Y (cFl V k) (kFl V ψ k) ≤ V.prod.top M :=
      (h.mreg.Y_le_top (cFl_pos h k) (kFl_pos h k)).trans (h.mreg.top_mono (kFl_pos h k)
        ((kN_mem h z k).1.trans (kN_mem h z k).2))
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hl hw.le)
    have h6 : bef V.tr s j k / mm * (V.prod.α + V.prod.γ) * V.prod.top M
        ≤ RbV V mm M * bef V.tr s j k := by
      unfold RbV
      have : bef V.tr s j k / mm * (V.prod.α + V.prod.γ) * V.prod.top M
        = (V.prod.α + V.prod.γ) * V.prod.top M / mm * bef V.tr s j k := by ring
      linarith
    have h7 := mul_nonneg (RbV_nonneg h hmm) h0
    have h8 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ F by linarith) h7
    linarith
  have h3 := le_of_mul_le_mul_right h2 ht
  have h4 := mul_le_mul_of_nonneg_right h1 hc
  have h5 := mul_le_mul_of_nonneg_left hcle (div_nonneg h0 hmm.le)
  have h6 := mul_le_mul_of_nonneg_left (split_pos h hz k).2.1 hl
  linarith

omit [Fintype Nd] in
/-- More capacity at a next node adds at most its marginal income there, also for who owes. -/
theorem incL_le {a : I → Nd → ℝ} (l : LoanOK V lbar M mm F ψ s) (hF : 2 ≤ F) (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n) (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {n k : Nd}
    (hk : V.tr.par k = some n) (hJ : 0 < topN V (hold ψ M) z n - baseN V z n) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I)
    (ho : -bef V.tr s j k ≤ ain (fr V) j (a j) k) :
    incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      ≤ mInc V (hold ψ M) z a k j
        * ((θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc) := by
  have hi : Inner V n := ⟨k, hk⟩
  have hP := h.mreg
  have hK := kN_pos h z k
  have hKe : kN V (hold ψ M) z k = hold ψ M n (z n 0) := by unfold kN; rw [hk]
  have hCe : cap V z k = capTh V (hold ψ M) z n (z n 3) := by
    have e1 : cap V z k = z n 1 := by unfold cap; rw [hk]
    have e2 : capOut V (hold ψ M) z n = capTh V (hold ψ M) z n (z n 3) := by
      unfold capOut; exact ite_eq_left hi
    rw [e1, hcap n, e2]
  obtain ⟨hC, hD⟩ := capTh_dem h hz hi hJ hθ
  obtain ⟨hC2, hD2⟩ := capTh_dem h hz hi hJ (hz n).2.2.2
  rw [← hKe] at hD hD2
  have hsp : ∀ t, spN V (hold ψ M) z n t
      = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
    unfold spN; exact ite_eq_left hi
  set dC := capTh V (hold ψ M) z n θ - capTh V (hold ψ M) z n (z n 3) with hdC
  have hdC' : dC = (θ - z n 3) * (topN V (hold ψ M) z n - baseN V z n) / V.bc := by
    rw [hdC]; unfold capTh; rw [hsp, hsp]; ring
  have hbse := hP.bs_pos hK
  have o1 := hP.Y_binding hC hK hD
  have o2 := hP.Y_binding hC2 hK hD2
  have r1 := hP.rn_eq hC hK
  have r2 := hP.rn_eq hC2 hK
  rw [min_eq_right hD] at r1
  rw [min_eq_right hD2] at r2
  have hY : V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
      - V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
      ≤ CompleteLoopVoteTree.mpc V (hold ψ M) z k * dC := by
    have ht := rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC2 hC
    have := mul_le_mul_of_nonneg_left ht hbse.le
    rw [o1, o2]
    unfold CompleteLoopVoteTree.mpc
    rw [hCe, hdC]
    linarith
  set Y1 := V.prod.Y (capTh V (hold ψ M) z n θ) (kN V (hold ψ M) z k)
  set Y2 := V.prod.Y (capTh V (hold ψ M) z n (z n 3)) (kN V (hold ψ M) z k)
  rw [← hdC']
  have e : incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
        - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3))
      = (xN V (hold ψ M) z a k j * ((V.prod.α - z k 2 * V.lam k) + V.prod.γ)
          + V.lab j k * (V.prod.ω - (1 - z k 2) * V.lam k)) * (Y1 - Y2)
        - xN V (hold ψ M) z a k j * V.prod.uc * dC := by
    unfold incN; rw [r1, r2, hdC]; ring
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left hY (coef_nonneg h hz l hF hmm hm j k ho)
  refine (sub_le_sub_right h1 _).trans (le_of_eq ?_)
  unfold mInc; ring

end Facts

/-! ## Who gains from a vote -/

section Gains

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch MM mm F : ℝ} {ψ : Nd → ℝ}
  {s : I → Nd → ℝ} (h : VHypT V lbar M ch ψ) {z : Plan Nd} (hz : z ∈ ZBox V MM ch)
  {a : I → Nd → ℝ}
  (hb : ∀ j, BestL V s a (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j)

include hb in
theorem eats_pos (j : I) (n : Nd) :
    0 < cN (fr V) (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a j) n := by
  have h1 := (hb j).2.1 n
  rwa [cN_liftV] at h1

include h hb

theorem gainsL_pos {j : I} {n : Nd} {y' : I → Nd → ℝ}
    (hg : GainsL V s a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 y') :
    0 < ∑ k, mu V (hold ψ M) z a j k * (y' j k - (nums V (hold ψ M) z).2 j k) := by
  obtain ⟨b, hbl, -, hbc, hlt⟩ := hg
  have hσ0 := one_pos.trans (h.σ_gt_one j)
  have h1 := gain_le hσ0 (h.σ_gt_one j).ne'
    (fun k => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos k)) (hb j) hbl hbc
  refine lt_of_lt_of_le (sub_pos.mpr hlt) (h1.trans (le_of_eq (sum_congr rfl fun k _ => ?_)))
  rw [cN_liftV]
  unfold mu lift
  show V.P.β j ^ V.tr.rank k * V.pr k * _ = _
  ring

theorem splitL_gain {j : I} {n : Nd} {τ : ℝ}
    (hg : GainsL V s a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (ySplit V (hold ψ M) z a n τ)) :
    0 < (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
  classical
  have h1 := gainsL_pos h hb hg
  have e : ∑ k, mu V (hold ψ M) z a j k
        * (ySplit V (hold ψ M) z a n τ j k - (nums V (hold ψ M) z).2 j k)
      = (τ - z n 2) * (V.lam n * yN V (hold ψ M) z n * dSplit V (hold ψ M) z a n j) := by
    rw [sum_eq_single n]
    · unfold ySplit dSplit; rw [ite_eq_left rfl]; ring
    · intro k _ hk; unfold ySplit; rw [ite_eq_right hk]; ring
    · intro hn; exact absurd (mem_univ n) hn
  rwa [e] at h1

theorem muL_pos (j : I) (n : Nd) : 0 < mu V (hold ψ M) z a j n :=
  mul_pos (mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n))
    (Real.rpow_pos_of_pos (eats_pos hb j n) _)

/-- Who owes brings in a debt no larger than the limit. -/
theorem owe_le (j : I) (n : Nd) :
    -bef V.tr s j n ≤ ain (fr V) j (a j) n := by
  have h1 : 0 ≤ ain (fr V) j (fun n => a j n + s j n) n := by
    show 0 ≤ (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => a j m + s j m)
    rcases V.tr.par n with _ | m
    · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
    · exact ((hb j).1 m).1
  rw [ain_lift] at h1
  have h2 : bef (fr V).tr s j n = bef V.tr s j n := rfl
  linarith

include hz

theorem investL_gain (l : LoanOK V lbar M mm F ψ s) (hF : 2 ≤ F) (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n) (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n) {j : I} {n : Nd}
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hg : GainsL V s a j n (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2
      (yInv V (hold ψ M) z a n θ)) :
    0 < (θ - z n 3)
      * (max 0 (topN V (hold ψ M) z n - baseN V z n) * dInv V (hold ψ M) z a n j) := by
  classical
  have h1 := gainsL_pos h hb hg
  have hgap := sub_nonneg.mpr (base_le_top h hz n)
  rw [max_eq_right hgap]
  by_cases hi : Inner V n
  · have hsp : ∀ t, spN V (hold ψ M) z n t
        = baseN V z n + t * (topN V (hold ψ M) z n - baseN V z n) := fun t => by
      unfold spN; exact ite_eq_left hi
    rcases hgap.eq_or_lt with hJ | hJ
    · exfalso
      have hs : ∀ t, spN V (hold ψ M) z n t = spN V (hold ψ M) z n (z n 3) := fun t => by
        rw [hsp, hsp, ← hJ]; ring
      refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
      have e : yInv V (hold ψ M) z a n θ j k = (nums V (hold ψ M) z).2 j k := by
        unfold yInv capTh iN; rw [hs θ]; simp
      rw [e, sub_self, mul_zero]
    · set Jn := topN V (hold ψ M) z n - baseN V z n with hJn
      have h2 : ∀ k, mu V (hold ψ M) z a j k
            * (yInv V (hold ψ M) z a n θ j k - (nums V (hold ψ M) z).2 j k)
          ≤ (if k = n then -((θ - z n 3) * Jn * (mu V (hold ψ M) z a j n
              * xN V (hold ψ M) z a n j)) else 0)
            + (θ - z n 3) * Jn * (if V.tr.par k = some n then
              mu V (hold ψ M) z a j k * mInc V (hold ψ M) z a k j / V.bc else 0) := fun k => by
        have hm' := (muL_pos h hb j k).le
        have e : yInv V (hold ψ M) z a n θ j k - (nums V (hold ψ M) z).2 j k
            = (if k = n then xN V (hold ψ M) z a n j
                * (iN V (hold ψ M) z n - spN V (hold ψ M) z n θ) else 0)
              + if V.tr.par k = some n then
                incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n θ)
                  - incN V (hold ψ M) z a j k (capTh V (hold ψ M) z n (z n 3)) else 0 := by
          unfold yInv; ring
        rw [e, mul_add]
        refine add_le_add (le_of_eq ?_) ?_
        · by_cases hkn : k = n
          · rw [ite_eq_left hkn, ite_eq_left hkn, hkn]; unfold iN; rw [hsp, hsp]; ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero]
        · by_cases hkn : V.tr.par k = some n
          · rw [ite_eq_left hkn, ite_eq_left hkn]
            refine (mul_le_mul_of_nonneg_left
              (incL_le h hz l hF hmm hm hcap hkn hJ hθ j (owe_le h hb j k)) hm').trans (le_of_eq ?_)
            ring
          · rw [ite_eq_right hkn, ite_eq_right hkn, mul_zero, mul_zero]
      have h3 := h1.trans_le (sum_le_sum fun k (_ : k ∈ univ) => h2 k)
      rw [sum_add_distrib, sum_ite_eq' univ n, ite_eq_left (mem_univ n), ← mul_sum] at h3
      refine h3.trans_le (le_of_eq ?_)
      unfold dInv; ring
  · exfalso
    have hs : ∀ t, spN V (hold ψ M) z n t = 0 := fun t => by unfold spN; exact ite_eq_right hi
    refine absurd h1 (not_lt.mpr (le_of_eq (sum_eq_zero fun k _ => ?_)))
    have e : yInv V (hold ψ M) z a n θ j k = (nums V (hold ψ M) z).2 j k := by
      unfold yInv iN
      rw [hs, hs, ite_eq_right (fun hk => hi ⟨k, hk⟩)]; simp
    rw [e, sub_self, mul_zero]

/-- **No other split and no other investment is carried (PROVED)**, when the slopes say so. -/
theorem votesL_of_slopes (l : LoanOK V lbar M mm F ψ s) (hF : 2 ≤ F) (hmm : 0 < mm)
    (hm : ∀ n, mm ≤ kFl V ψ n) (hcap : ∀ n, z n 1 = capOut V (hold ψ M) z n)
    (hs : SlopesL V (hold ψ M) z a) :
    (∀ n, ∀ τ ∈ Set.Icc (V.lo n) (V.hi n),
      ¬ MovesL V s (hold ψ M) z a n (ySplit V (hold ψ M) z a n τ)) ∧
    ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ MovesL V s (hold ψ M) z a n (yInv V (hold ψ M) z a n θ) := by
  refine ⟨fun n τ hτ => ?_, fun n θ hθ => ?_⟩
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (fun i => le_max_left _ _) hG)
      hτ (mul_nonneg (h.lam_nonneg n) (yN_pos h hz n).le) (hs.split_up n G hG)
      (hs.split_down n G hG) fun i hi => splitL_gain h hb (hg i hi)
  · rintro ⟨G, hG, hg⟩
    exact ballot_of_slopes (decisive_nonempty (V.keep.quota h.quota n) (fun i => le_max_left _ _) hG)
      hθ (le_max_left _ _) (hs.invest_up n G hG) (hs.invest_down n G hG)
      fun i hi => investL_gain h hz hb l hF hmm hm hcap hθ (hg i hi)

end Gains

/-! ## Existence when capital is read in its band -/

/-- An equilibrium as the fixed point gives it: capital carried out is read as zero if debts
were larger than claims. The range shows that this never happens. -/
structure HeldL [Fintype Nd] (V : VTree Nd I κ J) (s : I → Nd → ℝ) (ρ : Nd → ℝ → ℝ) (z : Plan Nd)
    (a : I → Nd → ℝ) : Prop where
  best : ∀ j, BestL V s a (nums V ρ z).1 (nums V ρ z).2 j
  clear : ∀ n, z n 0 = max 0 (∑ j, a j n)
  build : ∀ n, z n 1 = capOut V ρ z n
  slopes : SlopesL V ρ z a

section Exists

variable [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch mm F us : ℝ} {ψ : Nd → ℝ}
  {s : I → Nd → ℝ}

/-- One level of flat utility serves the plans counted from the limit. -/
theorem house_lift (h : VHypT V lbar M ch ψ) (hℓ : ∀ j, 0 < V.ℓ j) :
    ∃ δ Λ ybar : ℝ, 0 < δ ∧
    (∀ j n, ybar ≤ V.lab j n * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V n) (kFl V ψ n)) / 2) ∧
    NHyp (frame V fun j => flat (V.σ j) δ) δ Λ ybar := by
  obtain ⟨_, _, _, -, -, H⟩ := house_hyp h hℓ
  have hσ0 : ∀ j, 0 < V.σ j := fun j => one_pos.trans (h.σ_gt_one j)
  obtain ⟨ybar, hy0, hy⟩ := exists_pos_le
    (fun q : I × Nd => V.lab q.1 q.2 * ((V.prod.ω - (1 - V.tlo) * lbar)
      * V.prod.Y (cFl V q.2) (kFl V ψ q.2)) / 2) fun q =>
      half_pos (mul_pos (lab_pos (hℓ q.1) q.2) (low_pos h q.2))
  have hπ : ∀ (j : I) (n : Nd), 0 < V.P.β j ^ V.tr.rank n * V.pr n := fun j n =>
    mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set Λ := ∑ j, 1 / (V.σ j - 1)
  have hΛ : ∀ j, 1 / (V.σ j - 1) ≤ Λ := fun j =>
    single_le_sum (f := fun j => 1 / (V.σ j - 1))
      (fun i _ => (one_div_pos.mpr (sub_pos.mpr (h.σ_gt_one i))).le) (mem_univ j)
  obtain ⟨d, hd0, hdy, -, hd⟩ := exists_low h.σ_gt_one hπ hy0 Λ hy0
  exact ⟨d, Λ, ybar, hd0, fun j n => hy (j, n),
    { π_pos := hπ
      u_cont := fun j => flat_cont hd0
      u_mono := fun j => flat_mono (hσ0 j) (h.σ_gt_one j).ne' hd0
      u_sconc := fun j => flat_sconc (hσ0 j) (h.σ_gt_one j).ne' hd0
      δ_nonneg := hd0.le
      δ_le := hdy
      ybar_pos := hy0
      floor := Or.inr ⟨fun j c => (flat_le (h.σ_gt_one j) hd0 c).trans (hΛ j), fun j n => by
        show _ * flat (V.σ j) d d + _ < _ * flat (V.σ j) d ybar
        rw [flat_eq le_rfl, flat_eq hdy]; exact hd j n⟩
      K0_nonneg := H.K0_nonneg
      F0_nonneg := H.F0_nonneg
      F0_sum := H.F0_sum
      κ_nonneg := H.κ_nonneg
      κ_le := H.κ_le
      dep_nonneg := H.dep_nonneg
      dep_le := H.dep_le }⟩

/-- One step of the fixed point. -/
noncomputable def stepL (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (a : Plan Nd → I → Nd → ℝ) (N : ℕ)
    (z : Plan Nd) : Plan Nd := fun n =>
  ![max 0 (∑ j, a z j n), capOut V ρ z n,
    clamp (V.lo n) (V.hi n) (z n 2 + ∑ j, (V.rl n).weights (vw V ρ z (a z) n) j
      * sg N (dSplit V ρ z (a z) n j)),
    clamp 0 1 (z n 3 + ∑ j, (V.rl n).weights (vw V ρ z (a z) n) j
      * sg N (dInv V ρ z (a z) n j))]

/-- A bound on all claims, with what is lent added to incomes. -/
noncomputable def claimTopL (V : VTree Nd I κ J) (mm M us : ℝ) : ℝ :=
  V.P.K0 + ∑ n, Btop (RbV V mm M) (YbV V M + us) V.P.K0 (V.tr.rank n)

/-- **An equilibrium with loans under the reading, when every household works (PROVED).** -/
theorem heldL_workers (h : VHypT V lbar M ch ψ) (hℓ : ∀ j, 0 < V.ℓ j) (l : LoanOK V lbar M mm F ψ s)
    (hF : 2 ≤ F) (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) (hu0 : 0 ≤ us)
    (hus : ∀ n, ∑ j, s j n ≤ us) :
    ∃ z a, z ∈ ZBox V (claimTopL V mm M us) ch ∧ HeldL V s (hold ψ M) z a := by
  classical
  obtain ⟨δ, Λ, ybar, hδ, hy, H⟩ := house_lift h hℓ
  have hRb := RbV_nonneg h hmm
  have hYb : 0 ≤ YbV V M + us := add_nonneg (YbV_nonneg h) hu0
  set MM := claimTopL V mm M us with hMM
  set nl : Plan Nd → (Nd → ℝ) × (I → Nd → ℝ) := fun z =>
    ((nums V (hold ψ M) z).1, lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2) with hnl
  have hnum : ∀ {z}, z ∈ ZBox V MM ch → nl z ∈ Num Nd I ybar _ _ := fun hz =>
    numsL_mem h hz l hF hmm hm hus hy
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
  have hMM0 : 0 ≤ MM := add_nonneg H.K0_nonneg
    (sum_nonneg fun n _ => Btop_nonneg hRb hYb H.K0_nonneg _)
  have hmaps : ∀ N, ∀ z ∈ ZBox V MM ch, stepL V (hold ψ M) a N z ∈ ZBox V MM ch := by
    intro N z hz n
    refine ⟨⟨le_max_left _ _, max_le hMM0 ?_⟩, capOut_mem h hz n,
      clamp_mem (V.keep.lo_le h.tlo_le n) _, clamp_mem zero_le_one _⟩
    exact (sum_le_sum fun j _ => sub_le_self _ (l.nonneg j n)).trans
      (clm_sum_le H (hnum hz) hRb hYb n)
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

/-! ## Households that do not work -/

omit [Fintype Nd] in
/-- Loans that wages carry four times over are carried twice when a little labour is shared. -/
theorem mix_loan [Nonempty I] (h : VHypT V lbar M ch ψ) (l : LoanOK V lbar M mm 4 ψ s) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : LoanOK (mix V ε h0 h1) lbar M mm 2 ψ s where
  nonneg := l.nonneg
  carry := fun j n => by
    have h2 := l.carry j n
    have h3 := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ε by linarith) (lab_nonneg h j n)
    have h4 : 0 ≤ ε / Fintype.card I := by positivity
    have h5 := mul_le_mul_of_nonneg_right (show V.lab j n / 2 ≤ (1 - ε) * V.lab j n
      + ε / Fintype.card I by linarith) (low_pos h n).le
    show 2 * (RbV V mm M * bef V.tr s j n) ≤ ((1 - ε) * V.lab j n + ε / Fintype.card I) * _
    refine le_trans ?_ h5
    linarith

/-- **One floor of consumption for every small `ε` (PROVED)**, with loans. -/
theorem mixL_floor [Nonempty I] {MM : ℝ} (h : VHypT V lbar M ch ψ) (l : LoanOK V lbar M mm 4 ψ s)
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) (j : I) :
    ∃ c : Nd → ℝ, (∀ n, 0 < c n) ∧ ∀ ε (h0 : 0 < ε) (h1 : ε ≤ 1 / 2), ∀ z ∈ ZBox V MM ch,
      ∀ a, BestL (mix V ε h0 h1) s a (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j →
      ∀ n, c n ≤ cN (fr V) (nums (mix V ε h0 h1) (hold ψ M) z).1
        (nums (mix V ε h0 h1) (hold ψ M) z).2 j (a j) n := by
  set T := fr V with hT
  set q := (1 - V.P.δ) / 2 with hq
  have hd : 0 ≤ 1 - V.P.δ := sub_nonneg.mpr h.reg.δ_le_one
  have hq0 : 0 ≤ q := by positivity
  have hFx : 0 ≤ V.x0 j * V.P.K0 := mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  have hY := low_pos h
  set low : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0))
    + V.lq * V.ℓ j / 4 * ((V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V ψ n)) with hlow
  have hl : ∀ n, 0 < low n := fun n => by
    have h1 : 0 ≤ q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) :=
      mul_nonneg hq0 (mul_nonneg (pow_nonneg hq0 _) hFx)
    have h2 := mul_nonneg (div_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j))
      (show (0 : ℝ) ≤ 4 by norm_num)) (hY n).le
    rcases h.able j with h3 | ⟨h3, h4⟩
    · exact add_pos_of_nonneg_of_pos h1
        (mul_pos (div_pos (mul_pos V.keep.lq_pos h3) (by norm_num)) (hY n))
    · have hq1 : 0 < q := by rw [hq]; linarith
      exact add_pos_of_pos_of_nonneg
        (mul_pos hq1 (mul_pos (pow_pos hq1 _) (mul_pos h3 h.reg.K0_pos))) h2
  have hπ : ∀ n, 0 < T.π j n := fun n => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  set B := ∑ k, T.π j k * low k ^ (1 - V.σ j) with hB
  have hBn : ∀ n, 0 < T.π j n * low n ^ (1 - V.σ j) := fun n =>
    mul_pos (hπ n) (Real.rpow_pos_of_pos (hl n) _)
  refine ⟨fun n => (T.π j n / B) ^ (1 / (V.σ j - 1)), fun n => Real.rpow_pos_of_pos
    (div_pos (hπ n) (sum_pos (fun k _ => hBn k) ⟨n, mem_univ n⟩)) _, fun ε h0 h1 z hz a hb n => ?_⟩
  -- the plan that carries out half of what may be carried, counted from the limit
  set pl : Nd → ℝ := fun n => q * (q ^ V.tr.rank n * (V.x0 j * V.P.K0)) with hpl
  have hain : ∀ n, ain T j pl n = q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n => by
    show (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some m => pl m) = _
    rcases hp : V.tr.par n with _ | m
    · simp [V.tr.rank_root n hp]
    · rw [V.tr.rank_par n m hp, pow_succ]; simp only [hpl]; ring
  have hx : ∀ n, 0 ≤ q ^ V.tr.rank n * (V.x0 j * V.P.K0) := fun n =>
    mul_nonneg (pow_nonneg hq0 _) hFx
  have hbl := best_low (E := T) (b := pl) (low := low) (B := B) (h.σ_gt_one j) hπ hb
    (fun n => ⟨mul_nonneg hq0 (hx n), fun _ => ?_⟩) hl (fun n => ?_) hB.ge n
  · exact hbl.trans (le_of_eq (cN_liftV (V := V) j n))
  · rw [hain]
    exact mul_le_mul_of_nonneg_right (by show q ≤ 1 - V.P.δ; rw [hq]; linarith) (hx n)
  · have hr := (ret_mem h hz hmm hm n).1
    have h2 := lift_low (mix_hyp h h0 h1).1 hz (mix_loan h l h0 h1) le_rfl hmm hm j n
    have hy : V.lq * V.ℓ j / 4 * ((V.prod.ω - (1 - V.tlo) * lbar)
        * V.prod.Y (cFl V n) (kFl V ψ n)) ≤ lift V.tr s (nums (mix V ε h0 h1) (hold ψ M) z).1
          (nums (mix V ε h0 h1) (hold ψ M) z).2 j n := by
      have h3 : V.lq * V.ℓ j / 2 ≤ (1 - ε) * V.lab j n + ε / Fintype.card I := by
        have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ 1 - ε by linarith) (lab_nonneg h j n)
        have := V.keep.lab_low j n
        have : 0 ≤ ε / Fintype.card I := by positivity
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (hY n).le
      have h5 : ((1 - ε) * V.lab j n + ε / Fintype.card I) * ((V.prod.ω - (1 - V.tlo) * lbar)
        * V.prod.Y (cFl V n) (kFl V ψ n)) / 2 + s j n ≤ _ := h2
      refine le_trans ?_ h5
      linarith [l.nonneg j n]
    have h5 := mul_le_mul_of_nonneg_right hr (hx n)
    unfold cN
    rw [hain]
    show q * _ + _ ≤ (nums (mix V ε h0 h1) (hold ψ M) z).1 n * _
      + lift V.tr s (nums (mix V ε h0 h1) (hold ψ M) z).1 (nums (mix V ε h0 h1) (hold ψ M) z).2 j n
      - q * _
    have h6 : (1 - V.P.δ) = q + q := by rw [hq]; ring
    rw [h6] at h5
    have h7 : (nums V (hold ψ M) z).1 n = (nums (mix V ε h0 h1) (hold ψ M) z).1 n := rfl
    rw [h7] at h5
    linarith

/-- **An equilibrium with loans under the reading (PROVED).** A household may have no labour,
when it starts with some claims. Then it may not owe. -/
theorem heldL_exists [Nonempty I] (h : VHypT V lbar M ch ψ) (l : LoanOK V lbar M mm 4 ψ s)
    (hmm : 0 < mm) (hm : ∀ n, mm ≤ kFl V ψ n) :
    ∃ MM z a, z ∈ ZBox V MM ch ∧ HeldL V s (hold ψ M) z a := by
  classical
  set us := ∑ n, ∑ j, s j n with husd
  have hs0 : ∀ n, 0 ≤ ∑ j, s j n := fun n => sum_nonneg fun j _ => l.nonneg j n
  have hu0 : 0 ≤ us := sum_nonneg fun n _ => hs0 n
  have hus : ∀ n, ∑ j, s j n ≤ us := fun n =>
    single_le_sum (f := fun n => ∑ j, s j n) (fun i _ => hs0 i) (mem_univ n)
  set MM := claimTopL V mm M us
  set T := fr V with hT
  have he : ∀ N : ℕ, 0 < 1 / ((N : ℝ) + 2) ∧ 1 / ((N : ℝ) + 2) ≤ 1 / 2 := fun N =>
    ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith [N.cast_nonneg (α := ℝ)])⟩
  set e : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 2) with hedef
  have hex : ∀ N, ∃ z a, z ∈ ZBox V MM ch ∧
      HeldL (mix V (e N) (he N).1 (he N).2) s (hold ψ M) z a := fun N => by
    obtain ⟨h1, h2⟩ := mix_hyp h (he N).1 (he N).2
    exact heldL_workers h1 h2 (mix_loan h l (he N).1 (he N).2) le_rfl hmm hm hu0 hus
  choose w b hw hv using hex
  have hblo : ∀ N j n, -s j n ≤ b N j n := fun N j n => by
    have h1 : 0 ≤ b N j n + s j n := (((hv N).best j).1 n).1
    linarith
  have hbS : ∀ N j n, b N j n ≤ MM + us := fun N j n => by
    have h1 := ((hv N).clear n).symm.le.trans (hw N n).1.2
    have h2 := (le_max_right 0 (∑ j, b N j n)).trans h1
    have h4 : ∀ i, 0 ≤ b N i n + s i n := fun i => by linarith [hblo N i n]
    have h3 := single_le_sum (f := fun j => b N j n + s j n) (fun i _ => h4 i) (mem_univ j)
    simp only [sum_add_distrib] at h3
    linarith [hus n, l.nonneg j n]
  have hsj : ∀ j n, s j n ≤ us := fun j n =>
    (single_le_sum (f := fun j => s j n) (fun i _ => l.nonneg i n) (mem_univ j)).trans (hus n)
  have hcomp : IsCompact (ZBox V MM ch ×ˢ
      Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : Nd => Set.Icc (-us) (MM + us)) := by
    rw [zbox_eq]
    exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨z, a⟩, ⟨hz, -⟩, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun N => (w N, b N))
    fun N => ⟨hw N, fun j _ n _ => ⟨by linarith [hblo N j n, hsj j n], hbS N j n⟩⟩
  have hlz : Tendsto (fun N => w (φ N)) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hlim
  have hla : ∀ j n, Tendsto (fun N => b (φ N) j n) atTop (𝓝 (a j n)) := fun j n =>
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((continuous_snd.tendsto _).comp hlim) j) n
  have lim : ∀ {f : Plan Nd → ℝ}, ContinuousOn f (ZBox V MM ch) →
      Tendsto (fun N => f (w (φ N))) atTop (𝓝 (f z)) := fun hf =>
    (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlz, Eventually.of_forall fun n => hw _⟩)
  have hle : ∀ j n, Tendsto (fun N => (mix V (e (φ N)) (he _).1 (he _).2).lab j n) atTop
      (𝓝 (V.lab j n)) := fun j n => by
    have h1 : Tendsto e atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact this.inv_tendsto_atTop.congr fun N => by simp [hedef]
    have h2 := h1.comp hφ.tendsto_atTop
    have h3 := ((h2.const_sub 1).mul_const (V.lab j n)).add (h2.div_const (Fintype.card I : ℝ))
    rw [sub_zero, one_mul, zero_div, add_zero] at h3
    exact h3
  -- returns and incomes
  set R : ℕ → Nd → ℝ := fun N => (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).1
  set Yy : ℕ → I → Nd → ℝ := fun N =>
    (nums (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N))).2
  have hr : ∀ n, Tendsto (fun N => R N n) atTop (𝓝 ((nums V (hold ψ M) z).1 n)) := fun n =>
    lim ((capI_cont h n).div (kN_cont n) fun z _ => (kN_pos h z n).ne')
  have hy : ∀ j n, Tendsto (fun N => Yy N j n) atTop (𝓝 ((nums V (hold ψ M) z).2 j n)) :=
    fun j n => (hle j n).mul (lim (wgN_cont h n))
  have hyl : ∀ j n, Tendsto (fun N => lift V.tr s (R N) (Yy N) j n) atTop
      (𝓝 (lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j n)) := fun j n =>
    ((hy j n).sub ((hr n).mul_const _)).add_const _
  have hcl : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => ain T j (p N) n) atTop (𝓝 (ain T j p0 n)) := fun j p p0 hp n => by
    unfold ain
    rcases T.tr.par n with _ | m
    · exact tendsto_const_nhds
    · exact hp m
  have hcn : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      ∀ n, Tendsto (fun N => cN T (R N) (lift V.tr s (R N) (Yy N)) j (p N) n) atTop
        (𝓝 (cN T (nums V (hold ψ M) z).1
          (lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2) j p0 n)) := fun j p p0 hp n =>
    (((hr n).mul (hcl j p p0 hp n)).add (hyl j n)).sub (hp n)
  have hcna : ∀ j n, Tendsto (fun N => cN T (R N) (Yy N) j (b (φ N) j) n) atTop
      (𝓝 (cN T (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a j) n)) := fun j n =>
    (((hr n).mul (hcl j _ _ (hla j) n)).add (hy j n)).sub (hla j n)
  have hu : ∀ j (p : ℕ → Nd → ℝ) (p0 : Nd → ℝ), (∀ n, Tendsto (fun N => p N n) atTop (𝓝 (p0 n))) →
      (∀ n, 0 < cN T (nums V (hold ψ M) z).1
        (lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2) j p0 n) →
      Tendsto (fun N => uN T (V.σ j) (R N) (lift V.tr s (R N) (Yy N)) j (p N)) atTop
        (𝓝 (uN T (V.σ j) (nums V (hold ψ M) z).1
          (lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2) j p0)) :=
      fun j p p0 hp hpos => tendsto_finsetSum _ fun n _ => Tendsto.const_mul _ (by
    unfold crraUtility
    exact (((hcn j p p0 hp n).rpow_const (Or.inl (hpos n).ne')).sub_const 1).div_const _)
  -- plans stay best
  have hpos : ∀ j n, 0 < cN T (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j (a j) n :=
      fun j n => by
    obtain ⟨c, hc0, hc⟩ := mixL_floor (MM := MM) h l hmm hm j
    exact (hc0 n).trans_le (ge_of_tendsto' (hcna j n) fun N =>
      hc _ (he _).1 (he _).2 _ (hw _) _ ((hv (φ N)).best j) n)
  have hlas : ∀ j n, Tendsto (fun N => b (φ N) j n + s j n) atTop (𝓝 (a j n + s j n)) :=
    fun j n => (hla j n).add_const _
  have hbest : ∀ j, BestL V s a (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2 j := fun j => by
    have hpos' : ∀ n, 0 < cN T (nums V (hold ψ M) z).1
        (lift V.tr s (nums V (hold ψ M) z).1 (nums V (hold ψ M) z).2) j (fun n => a j n + s j n) n :=
      fun n => by rw [cN_liftV (V := V)]; exact hpos j n
    refine ⟨fun n => ⟨ge_of_tendsto' (hlas j n) fun N => (((hv (φ N)).best j).1 n).1, fun hκ =>
      le_of_tendsto_of_tendsto' (hlas j n) ((hcl j _ _ (hlas j) n).const_mul _) fun N =>
        (((hv (φ N)).best j).1 n).2 hκ⟩, hpos', fun p hp hpc => ?_⟩
    have h1 := hu j (fun _ => p) p (fun n => tendsto_const_nhds) hpc
    refine le_of_tendsto_of_tendsto h1 (hu j (fun N n => b (φ N) j n + s j n) _ (hlas j) hpos') ?_
    filter_upwards [eventually_all.mpr fun n => (hcn j (fun _ => p) p
      (fun n => tendsto_const_nhds) n).eventually_const_lt (hpc n)] with N hN
    exact ((hv (φ N)).best j).2.2 p hp hN
  -- the slopes of the ballots
  have hx : ∀ n j, Tendsto (fun N => xN V (hold ψ M) (w (φ N)) (b (φ N)) n j) atTop
      (𝓝 (xN V (hold ψ M) z a n j)) := fun n j =>
    (hcl j _ _ (hla j) n).div (lim (kN_cont n)) (kN_pos h z n).ne'
  have hvw : ∀ n j, Tendsto (fun N => vw V (hold ψ M) (w (φ N)) (b (φ N)) n j) atTop
      (𝓝 (vw V (hold ψ M) z a n j)) := fun n j => tendsto_const_nhds.max (hx n j)
  have hmu : ∀ j n, Tendsto (fun N => mu (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) j n)
      atTop (𝓝 (mu V (hold ψ M) z a j n)) := fun j n =>
    Tendsto.const_mul _ ((hcna j n).rpow_const (Or.inl (hpos j n).ne'))
  have hd1 : ∀ n j, Tendsto (fun N => dSplit (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) n j)
      atTop (𝓝 (dSplit V (hold ψ M) z a n j)) := fun n j =>
    (hmu j n).mul ((hle j n).sub (hx n j))
  have hmi : ∀ k j, Tendsto (fun N => mInc (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) k j)
      atTop (𝓝 (mInc V (hold ψ M) z a k j)) := fun k j => by
    have hm := mpc_cont (MM := MM) h k
    exact ((hx k j).mul (lim (((continuousOn_const.sub ((zc k 2).mul continuousOn_const)).mul
      hm).add ((continuousOn_const.mul hm).sub continuousOn_const)))).add
        ((hle j k).mul (lim ((continuousOn_const.sub
          ((continuousOn_const.sub (zc k 2)).mul continuousOn_const)).mul hm)))
  have hd2 : ∀ n j, Tendsto (fun N => dInv (mix V (e (φ N)) (he _).1 (he _).2) (hold ψ M) (w (φ N)) (b (φ N)) n j)
      atTop (𝓝 (dInv V (hold ψ M) z a n j)) := fun n j => by
    refine ((hmu j n).mul (hx n j)).neg.add (tendsto_finsetSum _ fun k _ => ?_)
    show Tendsto (fun N => if V.tr.par k = some n then _ else _) _ _
    by_cases hk : V.tr.par k = some n
    · simp only [ite_eq_left hk]
      exact ((hmu j k).mul (hmi k j)).div_const _
    · simp only [ite_eq_right hk]
      exact tendsto_const_nhds
  have hdec : ∀ n G, VotingPower.Decisive ((V.rl n).weights (vw V (hold ψ M) z a n)) (V.rl n).quota G →
      ∀ᶠ N in atTop, VotingPower.Decisive ((V.rl n).weights
        (vw V (hold ψ M) (w (φ N)) (b (φ N)) n)) (V.rl n).quota G := fun n G hG => by
    have h1 : ∀ j, Tendsto (fun N => (V.rl n).weights (vw V (hold ψ M) (w (φ N)) (b (φ N)) n) j)
        atTop (𝓝 ((V.rl n).weights (vw V (hold ψ M) z a n) j)) := fun j =>
      ((V.keep.cont h.weights_cont n j).tendsto _).comp (tendsto_pi_nhds.mpr (hvw n))
    exact ((tendsto_finsetSum _ fun j _ => h1 j).const_mul _).eventually_lt
      (tendsto_finsetSum _ fun j _ => h1 j) hG
  have hup : ∀ (d : I → ℝ) (dN : ℕ → I → ℝ), (∀ j, Tendsto (fun N => dN N j) atTop (𝓝 (d j))) →
      ∀ G : Finset I, ((∀ i ∈ G, 0 < d i) → ∀ᶠ N in atTop, ∀ i ∈ G, 0 < dN N i) ∧
        ((∀ i ∈ G, d i < 0) → ∀ᶠ N in atTop, ∀ i ∈ G, dN N i < 0) := fun d dN hd G =>
    ⟨fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_const_lt (hG i hi),
      fun hG => (eventually_all_finset G).mpr fun i hi => (hd i).eventually_lt_const (hG i hi)⟩
  have hend : ∀ (n : Nd) (i : Fin 4) (o : ℝ), (∀ᶠ N in atTop, w (φ N) n i = o) → z n i = o :=
    fun n i o ho => tendsto_nhds_unique (lim (zc n i))
      ((tendsto_const_nhds (x := o)).congr' (ho.mono fun N hN => hN.symm))
  refine ⟨MM, z, a, hz, hbest, fun n => ?_, fun n => ?_,
    { split_up := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).1 hd)).mono fun N hN => (hv (φ N)).slopes.split_up n G hN.1 hN.2)
      split_down := fun n G hG hd => hend n 2 _ (((hdec n G hG).and
        ((hup _ _ (hd1 n) G).2 hd)).mono fun N hN => (hv (φ N)).slopes.split_down n G hN.1 hN.2)
      invest_up := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).1 hd)).mono fun N hN => (hv (φ N)).slopes.invest_up n G hN.1 hN.2)
      invest_down := fun n G hG hd => hend n 3 _ (((hdec n G hG).and
        ((hup _ _ (hd2 n) G).2 hd)).mono fun N hN => (hv (φ N)).slopes.invest_down n G hN.1 hN.2) }⟩
  · exact tendsto_nhds_unique (lim (zc n 0)) ((tendsto_const_nhds.max
      (tendsto_finsetSum _ fun j _ => hla j n)).congr fun N => ((hv (φ N)).clear n).symm)
  · exact tendsto_nhds_unique (lim (zc n 1)) ((lim (capOut_cont h n)).congr fun N =>
      ((hv (φ N)).build n).symm)

end Exists

/-! ## Without the band -/

section Plain

variable {V : VTree Nd I κ J} {M : ℝ} {ψ : Nd → ℝ} {s : I → Nd → ℝ} {z : Plan Nd}
  {a : I → Nd → ℝ}

/-- **When capital stays in the band, the reading changes nothing (PROVED).** -/
theorem voteEqL_hold_iff [Fintype Nd] (hr : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M) :
    (VoteEqL V s (hold ψ M) z a ↔ VoteEqL V s plain z a) ∧
    (SlopesL V (hold ψ M) z a ↔ SlopesL V plain z a) := by
  have hk := kN_plain hr
  have hs := spN_plain hr
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [hs]
  have hy : yN V (hold ψ M) z = yN V plain z := by funext n; unfold yN; rw [hk]
  have hrn : rnN V (hold ψ M) z = rnN V plain z := by funext n; unfold rnN; rw [hk]
  have hc : capI V (hold ψ M) z = capI V plain z := by
    funext n; unfold capI; rw [hk, hi, hy, hrn]
  have hw : wgN V (hold ψ M) z = wgN V plain z := by funext n; unfold wgN; rw [hy]
  have hn : nums V (hold ψ M) z = nums V plain z := by unfold nums; rw [hk, hc, hw]
  have hx : xN V (hold ψ M) z a = xN V plain z a := by funext n j; unfold xN; rw [hk]
  have hv : vw V (hold ψ M) z a = vw V plain z a := by funext n j; unfold vw; rw [hx]
  have ho : capOut V (hold ψ M) z = capOut V plain z := by funext n; unfold capOut; rw [hi]
  have ht : capTh V (hold ψ M) z = capTh V plain z := by funext n θ; unfold capTh; rw [hs]
  have hinc : incN V (hold ψ M) z a = incN V plain z a := by
    funext j k C; unfold incN; rw [hx, hk]
  have h1 : ySplit V (hold ψ M) z a = ySplit V plain z a := by
    funext n τ j k; unfold ySplit; rw [hn, hy, hx]
  have h2 : yInv V (hold ψ M) z a = yInv V plain z a := by
    funext n θ j k; unfold yInv; rw [hn, hx, hi, hs, hinc, ht]
  have hm : MovesL V s (hold ψ M) z a = MovesL V s plain z a := by
    funext n y'; unfold MovesL; rw [hv, hn]
  have hmu : mu V (hold ψ M) z a = mu V plain z a := by funext j n; unfold mu; rw [hn]
  have hd1 : dSplit V (hold ψ M) z a = dSplit V plain z a := by
    funext n j; unfold dSplit; rw [hmu, hx]
  have hmp : CompleteLoopVoteTree.mpc V (hold ψ M) z = CompleteLoopVoteTree.mpc V plain z := by
    funext k; unfold CompleteLoopVoteTree.mpc; rw [hk]
  have hmi : mInc V (hold ψ M) z a = mInc V plain z a := by
    funext k j; unfold mInc; rw [hx, hmp]
  have hd2 : dInv V (hold ψ M) z a = dInv V plain z a := by
    funext n j; unfold dInv; rw [hmu, hx, hmi]
  refine ⟨?_, by
    constructor <;> rintro ⟨s1, s2, s3, s4⟩
    · rw [hv, hd1] at s1 s2
      rw [hv, hd2] at s3 s4
      exact ⟨s1, s2, s3, s4⟩
    · rw [← hv, ← hd1] at s1 s2
      rw [← hv, ← hd2] at s3 s4
      exact ⟨s1, s2, s3, s4⟩⟩
  constructor <;> rintro ⟨v1, v2, v3, v4, v5, v6, v7⟩
  · rw [hn] at v1
    rw [ho] at v3
    rw [hm, h1] at v6
    rw [hm, h2] at v7
    exact ⟨v1, v2, v3, v4, v5, v6, v7⟩
  · rw [← hn] at v1
    rw [← ho] at v3
    rw [← hm, ← h1] at v6
    rw [← hm, ← h2] at v7
    exact ⟨v1, v2, v3, v4, v5, v6, v7⟩

end Plain

/-! ## Floors that fall faster than capital wears -/

open CompleteLoopVoteTreeRange (Base VoteBase full full_prim least_output TreeOK hyp_of_base)
open CompleteLoopNodeRange (FamNums FamEdges FamFloor LabOK readK capAt row row_eq rowBefore
  fam_edges_exist)
open CompleteLoopCapitalRange (Prim)
open CompleteLoopTreeRange (floorAt)

omit [DecidableEq I] in
/-- **Floors that start again, with any factor up to `1-δ` (PROVED).** -/
theorem fast_floor {E : CompleteLoopOneChain.Econ I κ J} {lbar : ℝ} (p : Prim E lbar) {m q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ 1 - E.P.δ) (hm : 0 < m) (hmK : m ≤ E.P.K0) {tr : CompleteLoopTree.Tree Nd}
    {kap : Nd → ℝ} {k : ℕ} (hk : ∀ n, row tr kap n ≤ k) :
    FamFloor E tr kap (q ^ k) m (fun n => m * q ^ row tr kap n) ∧
      ∀ n, kap n = 0 → m * q ^ row tr kap n
        ≤ q * floorAt E tr (fun n => m * q ^ row tr kap n) n := by
  classical
  have hq1 : q ≤ 1 := hq.trans (by linarith [p.δ_nonneg])
  have hkb : ∀ n, rowBefore tr kap n ≤ k := fun n => by
    unfold rowBefore
    rcases tr.par n with _ | i
    · exact Nat.zero_le _
    · exact hk i
  have hb : ∀ n, m * q ^ rowBefore tr kap n ≤ floorAt E tr (fun n => m * q ^ row tr kap n) n :=
    fun n => by
    unfold floorAt rowBefore
    rcases tr.par n with _ | i
    · simpa using hmK
    · exact le_rfl
  have hc : ∀ n, kap n = 0 → m * q ^ row tr kap n
        ≤ q * floorAt E tr (fun n => m * q ^ row tr kap n) n := fun n hn => by
    rw [row_eq, ite_eq_right (by rw [hn]; exact zero_ne_one), pow_succ]
    have := mul_le_mul_of_nonneg_left (hb n) hq0.le
    linarith
  refine ⟨⟨fun n => by positivity, fun n => mul_le_of_le_one_right hm.le (pow_le_one₀ hq0.le hq1),
    fun n hn => ?_, fun n hn => (hc n hn).trans (mul_le_mul_of_nonneg_right hq ?_)⟩, hc⟩
  · rw [row_eq, ite_eq_left hn, pow_zero, mul_one]
    refine le_trans ?_ (hb n)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0.le hq1 (hkb n)) hm.le
  · exact (mul_nonneg hm.le (pow_nonneg hq0.le _)).trans (hb n)

/-! ## The range for the votes, with loans -/

section Range

variable [Fintype Nd] [DecidableEq Nd]

/-- **Capital stays in one band when payments pass between households (PROVED).** As `votesL_range`, with one more
part `pay` in incomes. What one gets another gives. At a shut node it takes at most the part `x` of pay. -/
theorem votesL_range_pay {V : VTree Nd I κ J} {lbar q g m M ch : ℝ} {k : ℕ} {s : I → Nd → ℝ}
    (b : Base V.toVData lbar) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g) (hg1 : 2 * g ≤ 1 - V.P.δ)
    (e : FamEdges (half (full V.toVData)) ((1 - V.topUp) * (V.prod.α - V.thi * lbar)) (V.prod.ω - (1 - V.tlo) * lbar)
      ((q * g ^ k) ^ V.prod.g) (g ^ k) m M)
    (hmK : m ≤ V.P.K0) (h : VHypT V lbar M ch (fun _ => m * g ^ k))
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hroot : q * V.prod.D (m * g ^ k) ≤ capTot V.P)
    (hcl : ∀ n, q * V.prod.D (m * g ^ k) ≤ V.cl n)
    (l : Lims V.tr V.kap V.P.δ s) (hs1 : ∀ n, 2 * ∑ j, s j n ≤ m * g ^ k)
    (hs2 : ∀ n, 2 * ∑ j, s j n ≤ V.prod.top (m * g ^ k))
    (hs3 : ∀ j n i, s j n ≤ V.lab j i * V.prod.top (m * g ^ k))
    {z : Plan Nd} {a : I → Nd → ℝ} {MM : ℝ} (hz : z ∈ ZBox V MM ch)
    (hclear : ∀ n, z n 0 = max 0 (∑ j, a j n)) {pay : I → Nd → ℝ} (hp0 : ∀ n, ∑ j, pay j n = 0) {x : ℝ}
    (hx : 2 * x ≤ 1)
    (hp1 : ∀ j n, V.kap n = 0 → -pay j n ≤ x * (nums V (hold (fun _ => m * g ^ k) M) z).2 j n)
    (hp2 : ∀ j n c, V.kap n = 0 → V.tr.par c = some n →
      s j c + pay j c ≤ (1 - 2 * x) * (V.lab j n * V.prod.top (m * g ^ k)))
    (hbest : ∀ j, BestN (fr V) (V.σ j) (nums V (hold (fun _ => m * g ^ k) M) z).1
      (lift V.tr s (nums V (hold (fun _ => m * g ^ k) M) z).1
        fun j n => (nums V (hold (fun _ => m * g ^ k) M) z).2 j n + pay j n) j fun n => a j n + s j n) :
    ∀ n, Inner V n → m * g ^ k ≤ ∑ j, a j n ∧ ∑ j, a j n ≤ M := by
  intro n hn
  have p := full_prim b
  have hd : 0 < 1 - V.P.δ := by linarith [b.δ_lt_one]
  have hg2 : g ≤ 1 - V.P.δ := by linarith
  have hgo : g ≤ 1 := by linarith [b.δ_pos]
  have hs := pow_pos hg k
  have hs1' : g ^ k ≤ 1 := pow_le_one₀ hg.le hgo
  have ha : 0 < (1 - V.topUp) * (V.prod.α - V.thi * lbar) := mul_pos (sub_pos.2 V.topUp_ok.2) (sub_pos.2 b.cap_ok)
  have hw : 0 < V.prod.ω - (1 - V.tlo) * lbar := by linarith [b.wage_ok]
  have hη := Real.rpow_pos_of_pos (mul_pos hq hs) V.prod.g
  have hm := e.m_pos
  have hθ := mul_pos hm hs
  have hSa : (fun n => ∑ j, ((a j n + s j n) - s j n)) = fun n => ∑ j, a j n := by
    funext n; simp only [add_sub_cancel_right]
  have hread : ∀ n, readK (full V.toVData) V.tr (fun _ => m * g ^ k) M
      (fun n => ∑ j, a j n) n = kN V (hold (fun _ => m * g ^ k) M) z n := fun n => by
    unfold readK capAt floorAt kN
    rcases V.tr.par n with _ | i
    · show max V.P.K0 (min V.P.K0 M) = V.P.K0
      rw [min_eq_left h.K0_le, max_self]
    · show max (m * g ^ k) (min (∑ j, a j i) M) = max (m * g ^ k) (min (z i 0) M)
      rw [hclear]
      rcases le_total 0 (∑ j, a j i) with h0 | h0
      · rw [max_eq_right h0]
      · rw [max_eq_left h0, max_eq_left ((min_le_left _ _).trans (h0.trans hθ.le)),
          max_eq_left ((min_le_left _ _).trans hθ.le)]
  obtain ⟨hf, hfc⟩ := fast_floor p hg hg2 hm hmK hrow
  have hψ : ∀ n, m * g ^ k ≤ m * g ^ row V.tr V.kap n := fun n =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le hgo (hrow n)) hm.le
  have hcapq : ∀ n, q * V.prod.D (g ^ k * m) ≤ cap V z n := fun n => by
    rw [mul_comm _ m]
    unfold cap
    rcases V.tr.par n with _ | i
    · exact hroot
    · exact (hcl i).trans (hz i).2.1.1
  have hfy : ∀ n, V.prod.top (m * g ^ k)
      ≤ CompleteLoopTreeRange.fY (full V.toVData) (m * g ^ row V.tr V.kap n) := fun n => by
    have h1 := b.mreg.top_mono hθ (hψ n)
    have h2 := mul_nonneg hd.le (hθ.le.trans (hψ n))
    show _ ≤ V.prod.top _ + (1 - V.P.δ) * _
    linarith
  have hF : FamNums (full V.toVData) V.tr ((1 - V.topUp) * (V.prod.α - V.thi * lbar))
      (V.prod.ω - (1 - V.tlo) * lbar) ((q * g ^ k) ^ V.prod.g) m M
      (fun _ => m * g ^ k) (fun n => m * g ^ row V.tr V.kap n) (fun n => ∑ j, a j n)
      (yN V (hold (fun _ => m * g ^ k) M) z)
      (nums V (hold (fun _ => m * g ^ k) M) z).1
      (nums V (hold (fun _ => m * g ^ k) M) z).2 V.lab :=
    { out := fun n x hx _ hxK hxm => by
        rw [hread] at hxK
        exact least_output b.mreg b.top hx hxK hxm hq hq1 hs hs1' (hcapq n)
      ret := fun n => by
        rw [hread]
        have hK := kN_pos h z n
        have h6 := pay_low h hz n (hz n).2.2.2
        show _ + (1 - V.P.δ) ≤ capI V _ z n / kN V _ z n
        rw [le_div_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']
        unfold CompleteLoopVoteTree.capI iN
        linarith
      wage := fun j n => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (split_pos h hz n).2.1 (yN_pos h hz n).le) (lab_nonneg h j n)
      pay := fun j n => by
        rw [hread]
        have hK := kN_pos h z n
        have hY := (yN_pos h hz n).le
        have hd' := mul_nonneg hd.le hK.le
        have h5 : V.prod.ω - (1 - z n 2) * V.lam n ≤ 1 := by
          have := mul_nonneg (sub_nonneg.mpr (((hz n).2.2.1.2.trans (V.keep.hi_le n)).trans
            h.thi_le_one)) (h.lam_nonneg n)
          linarith [b.mreg.shares, b.mreg.α_pos, b.mreg.γ_pos]
        have h6 := mul_le_mul_of_nonneg_right h5 hY
        have h7 := b.mreg.Y_le_top (cap_pos h hz n) hK
        refine mul_le_mul_of_nonneg_left ?_ (lab_nonneg h j n)
        show wgN V _ z n ≤ V.prod.top (kN V _ z n) + (1 - V.P.δ) * kN V _ z n
        unfold wgN
        unfold yN at h6 hY ⊢
        linarith
      goods := fun n => by
        rw [hread]
        have hK := kN_pos h z n
        have hY := yN_pos h hz n
        show CompleteLoopVoteTree.capI V _ z n / kN V _ z n * kN V _ z n
          + ∑ j, V.lab j n * wgN V _ z n ≤ _
        rw [div_mul_cancel₀ _ hK.ne', ← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
        have h5 := (spN_bounds h hz n (hz n).2.2.2).1
        have h6 := (rnN_bounds h hz n).2
        have h7 := mul_nonneg (h.lam_nonneg n) hY.le
        have h8 := mul_le_mul_of_nonneg_right b.mreg.shares hY.le
        have h9 := b.mreg.Y_le_top (cap_pos h hz n) hK
        show CompleteLoopVoteTree.capI V _ z n + wgN V _ z n
          ≤ V.prod.top (kN V _ z n) + (1 - V.P.δ) * kN V _ z n
        unfold CompleteLoopVoteTree.capI wgN iN
        unfold yN at h6 h7 h8 ⊢
        linarith }
  have hsm : SmallLims (full V.toVData) V.tr V.kap s V.lab (fun _ => m * g ^ k)
      (fun n => m * g ^ row V.tr V.kap n) :=
    { cap := hs1
      goods := fun n c _ => (hs2 c).trans (hfy n)
      room := fun n hcl => by
        have h1 := hfc n hcl
        have h2 : 2 * (m * g ^ row V.tr V.kap n)
            ≤ (1 - V.P.δ) * floorAt (full V.toVData) V.tr (fun n => m * g ^ row V.tr V.kap n) n := by
          have h3 : 0 ≤ floorAt (full V.toVData) V.tr (fun n => m * g ^ row V.tr V.kap n) n :=
            nonneg_of_mul_nonneg_right ((hθ.le.trans (hψ n)).trans h1) hg
          have := mul_le_mul_of_nonneg_right hg1 h3
          linarith
        show _ ≤ (1 - V.P.δ) * _
        linarith [hs1 n, hψ n, sum_nonneg fun j (_ : j ∈ univ) => l.nonneg j n]
      work := fun j n c _ _ => (hs3 j c n).trans
        (mul_le_mul_of_nonneg_left (hfy n) (lab_nonneg h j n)) }
  have h4 := loan_range_pay (E := full V.toVData) (x0 := V.x0) (pr := V.pr)
    (p := fun j n => a j n + s j n) p ha hw hη hs hs1'
    b.δ_lt_one e hf (fun _ => hθ) hψ h.x0_sum h.kap_open h.pr_pos hsum
    ⟨lab_nonneg h, V.keep.lab_sum h.ℓ_sum, V.keep.lab_shut⟩ l hsm hp0 (by linarith) hp1
    (fun j n c h1 h2 => (hp2 j n c h1 h2).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hfy n) (lab_nonneg h j n)) (by linarith)))
    (by rw [hSa]; exact hF) hbest n hn
  simp only [add_sub_cancel_right] at h4
  exact ⟨(hψ n).trans h4.1, h4.2⟩

/-- **Capital stays in one band when loans are small (PROVED).** -/
theorem votesL_range {V : VTree Nd I κ J} {lbar q g m M ch : ℝ} {k : ℕ} {s : I → Nd → ℝ}
    (b : Base V.toVData lbar) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g) (hg1 : 2 * g ≤ 1 - V.P.δ)
    (e : FamEdges (half (full V.toVData)) ((1 - V.topUp) * (V.prod.α - V.thi * lbar)) (V.prod.ω - (1 - V.tlo) * lbar)
      ((q * g ^ k) ^ V.prod.g) (g ^ k) m M)
    (hmK : m ≤ V.P.K0) (h : VHypT V lbar M ch (fun _ => m * g ^ k))
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, (∃ c, V.tr.par c = some n) →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hroot : q * V.prod.D (m * g ^ k) ≤ capTot V.P)
    (hcl : ∀ n, q * V.prod.D (m * g ^ k) ≤ V.cl n)
    (l : Lims V.tr V.kap V.P.δ s) (hs1 : ∀ n, 2 * ∑ j, s j n ≤ m * g ^ k)
    (hs2 : ∀ n, 2 * ∑ j, s j n ≤ V.prod.top (m * g ^ k))
    (hs3 : ∀ j n i, s j n ≤ V.lab j i * V.prod.top (m * g ^ k))
    {z : Plan Nd} {a : I → Nd → ℝ} {MM : ℝ} (hz : z ∈ ZBox V MM ch)
    (hv : HeldL V s (hold (fun _ => m * g ^ k) M) z a) :
    ∀ n, Inner V n → m * g ^ k ≤ ∑ j, a j n ∧ ∑ j, a j n ≤ M :=
  votesL_range_pay b hq hq1 hg hg1 e hmK h hrow hsum hroot hcl l hs1 hs2 hs3 hz hv.clear (pay := fun _ _ => 0)
    (x := 0) (fun _ => sum_const_zero) (by norm_num) (fun _ _ _ => by simp)
    (fun j n c _ _ => by simpa using hs3 j c n) (by simp only [add_zero]; exact hv.best)

end Range

/-! ## Loans on every tree, from primitives -/

/-- **What the limits on loans have to meet (PROVED to suffice).** They wear down while
financing is shut, nobody owes out of a last date, and each is at most `ε` times the
household's least labour. So who never works may not owe. -/
structure SmallLoans (V : VTree Nd I κ J) (ε : ℝ) (s : I → Nd → ℝ) : Prop where
  lims : Lims V.tr V.kap V.P.δ s
  last : ∀ j n, ¬ Inner V n → s j n = 0
  small : ∀ j n, s j n ≤ ε * (V.lq * V.ℓ j)

/-- **One band for every finite tree (PROVED).** Technology, patience, the bound on the levy and a bound `k` on
closures in a row give the edges `m` and `M`, a part `q` of capacity and its floor `c`. They serve every finite
tree. -/
theorem band_data [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar) (k : ℕ) :
    ∃ q m M c ch : ℝ, 0 < q ∧ q ≤ 1 ∧ 0 < m ∧ m ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧
      FamEdges (half (full D)) ((1 - D.topUp) * (D.prod.α - D.thi * lbar)) (D.prod.ω - (1 - D.tlo) * lbar)
        ((q * ((1 - D.P.δ) / 2) ^ k) ^ D.prod.g) (((1 - D.P.δ) / 2) ^ k) m M ∧
      0 < c ∧ c ≤ capTot D.P ∧ c = q * D.prod.D (m * ((1 - D.P.δ) / 2) ^ k) ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J), V.toVData = D → V.cl = (fun _ => c) →
        TreeOK V.tr V.lam V.kap V.pr lbar k →
        VHypT V lbar M ch (fun _ => m * ((1 - D.P.δ) / 2) ^ k) := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  set g := (1 - D.P.δ) / 2 with hgd
  have hg : 0 < g := by rw [hgd]; linarith
  have hg1 : g ≤ 1 := by rw [hgd]; linarith [b.δ_pos]
  have hs := pow_pos hg k
  have hs1 : g ^ k ≤ 1 := pow_le_one₀ hg.le hg1
  have hK0 := b.reg.K0_pos
  have hD0 := b.mreg.D_pos hK0
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ := CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  have ha' : 0 < D.prod.α - D.thi * lbar := by linarith [b.cap_ok]
  have ha : 0 < (1 - D.topUp) * (D.prod.α - D.thi * lbar) := mul_pos (sub_pos.2 D.topUp_ok.2) ha'
  have hw : 0 < D.prod.ω - (1 - D.tlo) * lbar := by linarith [b.wage_ok]
  have haw : (1 - D.topUp) * (D.prod.α - D.thi * lbar) + (D.prod.ω - (1 - D.tlo) * lbar) < 1 := by
    have h1 := mul_nonneg (b.tlo_nonneg.trans b.tlo_le) b.lbar_nonneg
    have h2 := mul_nonneg (sub_nonneg.mpr (b.tlo_le.trans b.thi_le_one)) b.lbar_nonneg
    linarith [b.mreg.shares, b.mreg.γ_pos, mul_nonneg D.topUp_ok.1 ha'.le]
  have hqs := mul_pos hq0 hs
  obtain ⟨m, M, e, h4⟩ := fam_edges_exist (half_prim (full_prim b.toBase)) ha hw haw
    (Real.rpow_pos_of_pos hqs D.prod.g)
    (Real.rpow_le_one hqs.le ((mul_le_of_le_one_left hs.le hq1).trans hs1)
      (b.mreg.γ_pos.le.trans b.mreg.γ_le_g)) hs hs1 b.δ_pos b.δ_lt_one b.top.zero b.top.inf
  have h3 := e.m_pos
  have h5 : D.P.K0 ≤ M := e.le_M
  have h4 : m ≤ D.P.K0 := h4
  set m0 := m * g ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right h3.le hs1).trans h4
  have hDm := b.mreg.D_pos hm
  set c := q * D.prod.D m0 with hc
  have hc0 : 0 < c := mul_pos hq0 hDm
  have hcq : c ≤ q0 * D.prod.D m0 := mul_le_mul_of_nonneg_right (min_le_left _ _) hDm.le
  obtain ⟨hcD, hrent⟩ := hq m0 hm c hc0 hcq
  have hcT : c ≤ capTot D.P := by
    have h6 := mul_le_mul_of_nonneg_left (b.mreg.D_mono hm hmK) hq0.le
    have h7 := mul_le_mul_of_nonneg_right (min_le_right q0 (capTot D.P / D.prod.D D.P.K0)) hD0.le
    rw [div_mul_cancel₀ _ hD0.ne'] at h7
    exact h6.trans h7
  refine ⟨q, m, M, c, max (capTot D.P) (D.prod.D M), hq0, hq1, h3, h4, h5, e, hc0, hcT, rfl,
    fun Nd _ _ V hV hcl t => ?_⟩
  subst hV
  exact hyp_of_base b t hcl hm hmK h5 hc0 hcT (le_max_left _ _) (le_max_right _ _) hcD hrent

/-- **An equilibrium with loans on every finite tree, from primitives (PROVED).** Technology,
patience, labour, the bound on the levy and a bound `k` on closures in a row give one floor
and one top for capital, one floor for capacity and one `ε > 0`. They serve every finite tree
and all limits up to `ε` times a household's labour. Returns stay below `R`. What a household
has from work after the return on its old limit is at least `wl` for each unit of labour. -/
theorem loans_on_every_tree [Nonempty I] {D : VData I κ J} {lbar : ℝ} (b : VoteBase D lbar)
    (k : ℕ) :
    ∃ m0 M c ch ε R wl, 0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < c ∧ 0 < ε ∧ 0 < wl ∧
      ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J), V.toVData = D →
        V.cl = (fun _ => c) → TreeOK V.tr V.lam V.kap V.pr lbar k →
        VHypT V lbar M ch (fun _ => m0) ∧ ∀ s, SmallLoans V ε s →
          LoanOK V lbar M m0 4 (fun _ => m0) s ∧ ∃ z a, VoteEqL V s plain z a ∧ SlopesL V plain z a ∧
            (∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∃ MM, z ∈ ZBox V MM ch) ∧
            ∀ n, (1 - V.P.δ ≤ (nums V plain z).1 n ∧ (nums V plain z).1 n ≤ R) ∧
              ∀ j, V.lq * V.ℓ j * wl ≤ lift V.tr s (nums V plain z).1 (nums V plain z).2 j n := by
  obtain ⟨q, m, M, c, ch, hq0, hq1, h3, h4, h5, e, hc0, hcT, hcq, hyp⟩ := band_data.{w} b k
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  set g := (1 - D.P.δ) / 2 with hgd
  have hg : 0 < g := by rw [hgd]; linarith
  have hg1 : g ≤ 1 := by rw [hgd]; linarith [b.δ_pos]
  have hs := pow_pos hg k
  have hs1 : g ^ k ≤ 1 := pow_le_one₀ hg.le hg1
  have hK0 := b.reg.K0_pos
  have hw : 0 < D.prod.ω - (1 - D.tlo) * lbar := by linarith [b.wage_ok]
  set m0 := m * g ^ k with hm0
  have hm : 0 < m0 := mul_pos h3 hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right h3.le hs1).trans h4
  have hT := CompleteLoopVoteTreeRange.top_pos' b.mreg hm
  set Rb := (D.prod.α + D.prod.γ) * D.prod.top M / m0 + 1 with hRb
  have hRb0 : 0 < Rb := by
    have := b.mreg.α_pos
    have := b.mreg.γ_pos
    have := CompleteLoopVoteTreeRange.top_pos' b.mreg (hK0.trans_le h5)
    rw [hRb]; positivity
  set F := (D.prod.ω - (1 - D.tlo) * lbar) * D.prod.Y c m0 with hFd
  have hF : 0 < F := mul_pos hw (b.mreg.Y_pos hc0 hm)
  set ε := min (min (m0 / 2) (D.prod.top m0 / 2)) (F / (4 * Rb)) with hε
  have hε0 : 0 < ε := lt_min (lt_min (half_pos hm) (half_pos hT)) (div_pos hF (by positivity))
  have hε1 : 2 * ε ≤ m0 := by
    have := (min_le_left (min (m0 / 2) (D.prod.top m0 / 2)) (F / (4 * Rb))).trans (min_le_left _ _)
    linarith
  have hε2 : 2 * ε ≤ D.prod.top m0 := by
    have := (min_le_left (min (m0 / 2) (D.prod.top m0 / 2)) (F / (4 * Rb))).trans (min_le_right _ _)
    linarith
  have hε3 : 4 * (Rb * ε) ≤ F := by
    have h6 : ε ≤ F / (4 * Rb) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h6
    linarith
  refine ⟨m0, M, c, ch, ε, Rb, F / 2, hm, hmK, h5, hc0, hε0, half_pos hF,
    fun Nd _ _ V hV hcl t => ?_⟩
  subst hV
  have h : VHypT V lbar M ch (fun _ => m0) := hyp Nd V rfl hcl t
  refine ⟨h, fun s sl => ?_⟩
  have hlq := V.keep.lq_pos
  have hsl : ∀ j n i, s j n ≤ ε * V.lab j i := fun j n i =>
    (sl.small j n).trans (mul_le_mul_of_nonneg_left (V.keep.lab_low j i) hε0.le)
  have hss : ∀ n, ∑ j, s j n ≤ ε := fun n => by
    refine (sum_le_sum fun j _ => hsl j n n).trans ?_
    rw [← mul_sum, V.keep.lab_sum h.ℓ_sum n, mul_one]
  have hkF : ∀ n, m0 ≤ kFl V (fun _ => m0) n := fun n => by
    unfold kFl
    rcases V.tr.par n with _ | i
    · exact hmK
    · exact le_rfl
  have hcF : ∀ n, c ≤ cFl V n := fun n => by
    unfold cFl
    rcases V.tr.par n with _ | i
    · exact hcT
    · rw [hcl]
  have hbs : ∀ j n i, bef V.tr s j n ≤ ε * V.lab j i := fun j n i => by
    unfold bef
    rcases V.tr.par n with _ | i'
    · exact mul_nonneg hε0.le (lab_nonneg h j i)
    · exact hsl j i' i
  have hl : LoanOK V lbar M m0 4 (fun _ => m0) s :=
    { nonneg := sl.lims.nonneg
      carry := fun j n => by
        have h6 : RbV V m0 M = Rb := rfl
        have h7 : F ≤ (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V (fun _ => m0) n) :=
          mul_le_mul_of_nonneg_left (b.mreg.Y_mono hc0 (hcF n) hm (hkF n)) hw.le
        have h8 := mul_le_mul_of_nonneg_left (hbs j n n) hRb0.le
        have h9 := mul_le_mul_of_nonneg_left (hε3.trans h7) (lab_nonneg h j n)
        rw [h6]
        linarith }
  obtain ⟨MM, z, a, hz, hv⟩ := heldL_exists h hl hm hkF
  have hrg := votesL_range (V := V) b.toBase hq0 hq1 hg (by rw [hgd]; linarith) e h4 h t.rows
    t.pr_sum (hcq ▸ hcT) (fun n => by rw [hcl]; exact hcq.ge) sl.lims (fun n => by linarith [hss n])
    (fun n => by linarith [hss n]) (fun j n i => (hsl j n i).trans (by
      have := mul_le_mul_of_nonneg_right (show ε ≤ V.prod.top m0 by linarith) (lab_nonneg h j i)
      linarith)) hz hv
  have hclr : ∀ n, z n 0 = ∑ j, a j n := fun n => by
    rw [hv.clear n]
    refine max_eq_right ?_
    by_cases hi : Inner V n
    · exact hm.le.trans (hrg n hi).1
    · refine sum_nonneg fun j _ => ?_
      have h6 := ((hv.best j).1 n).1
      simp only [sl.last j n hi, add_zero] at h6
      exact h6
  have hr : ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n hn => by
    rw [hclr n]; exact hrg n hn
  obtain ⟨v1, v2⟩ := votesL_of_slopes h hz hv.best hl (by norm_num) hm hkF hv.build hv.slopes
  refine ⟨hl, z, a, (voteEqL_hold_iff hr).1.mp ⟨hv.best, hclr, hv.build, fun n => (hz n).2.2.1,
    fun n => (hz n).2.2.2, v1, v2⟩, (voteEqL_hold_iff (s := s) hr).2.mp hv.slopes, hr, ⟨MM, hz⟩,
    fun n => ?_⟩
  rw [← CompleteLoopVoteTreeBounds.nums_plain (V := V) hr]
  refine ⟨ret_mem h hz hm hkF n, fun j => ?_⟩
  have h6 := lift_low h hz hl (by norm_num) hm hkF j n
  have h7 : F ≤ (V.prod.ω - (1 - V.tlo) * lbar) * V.prod.Y (cFl V n) (kFl V (fun _ => m0) n) :=
    mul_le_mul_of_nonneg_left (b.mreg.Y_mono hc0 (hcF n) hm (hkF n)) hw.le
  have h8 := mul_le_mul (V.keep.lab_low j n) h7 hF.le (lab_nonneg h j n)
  linarith [sl.lims.nonneg j n]

/-! ## NEGATIVE: loans out of a last date -/

section Last

variable {Nd' I' : Type*} [Fintype Nd'] {T : TreeEcon Nd' I'} {r : Nd' → ℝ} {y : I' → Nd' → ℝ}
  {j : I'} {p : Nd' → ℝ} {σ : ℝ}

/-- Nobody carries anything out of a last date, counted from the limit. -/
theorem last_empty (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hπ : ∀ n, 0 < T.π j n) (hd : T.dep ≤ 1)
    (hF : 0 ≤ T.F0 j) (h : BestN T σ r y j p) {n : Nd'} (hn : ∀ k, T.tr.par k ≠ some n) : p n = 0 := by
  classical
  by_contra hne
  have hp : 0 < p n := lt_of_le_of_ne (h.1 n).1 (Ne.symm hne)
  set b : Nd' → ℝ := fun k => if k = n then 0 else p k with hbd
  have hain : ∀ k, ain T j b k = ain T j p k := fun k => by
    unfold ain
    rcases hk : T.tr.par k with _ | m
    · rfl
    · exact ite_eq_right fun e => hn k (by rw [hk, e])
  have h0 : ∀ k, 0 ≤ ain T j p k := fun k => by
    unfold ain
    rcases T.tr.par k with _ | m
    · exact hF
    · exact (h.1 m).1
  have hbl : Limits T j b := fun k => by
    rw [hain]
    by_cases hk : k = n
    · simp only [hbd, hk, ite_true]
      exact ⟨le_rfl, fun _ => mul_nonneg (sub_nonneg.mpr hd) (h0 _)⟩
    · simp only [hbd, hk, ite_false]; exact h.1 k
  have h1 := first_order hσ hσ1 hπ h hbl
  have h2 : ∀ k, T.π j k * (cN T r y j p k ^ (-σ) * dir T r j p b k)
      = if k = n then T.π j n * (cN T r y j p n ^ (-σ) * p n) else 0 := fun k => by
    unfold dir; rw [hain]
    by_cases hk : k = n
    · subst hk; simp [hbd]
    · simp [hbd, hk]
  rw [sum_congr rfl fun k _ => h2 k, sum_ite_eq' univ n] at h1
  simp only [mem_univ, ite_true] at h1
  linarith [mul_pos (hπ n) (mul_pos (Real.rpow_pos_of_pos (h.2.1 n) (-σ)) hp)]

end Last

/-- **NEGATIVE: drop only that nobody owes out of a last date (PROVED).** Whoever may owe there
owes as much as it may, since nobody comes to collect. Then capital carried out is below zero, and
no such allocation has capital in a band above zero. -/
theorem last_date_NEGATIVE [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ}
    {ρ : Nd → ℝ → ℝ} {s : I → Nd → ℝ} {z : Plan Nd} {a : I → Nd → ℝ} (h : VHypT V lbar M ch ψ)
    (hv : VoteEqL V s ρ z a) {n : Nd} (hn : ¬ Inner V n) (hs : 0 < ∑ j, s j n) :
    (∀ j, a j n = -s j n) ∧ z n 0 < 0 := by
  have h1 : ∀ j, a j n = -s j n := fun j => by
    have := last_empty (T := fr V) (one_pos.trans (h.σ_gt_one j)) (h.σ_gt_one j).ne'
      (fun k => mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos k)) h.reg.δ_le_one
      (mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le) (hv.best j) (n := n) fun k hk => hn ⟨k, hk⟩
    linarith
  refine ⟨h1, ?_⟩
  rw [hv.clear n, sum_congr rfl fun j _ => h1 j, sum_neg_distrib]
  linarith

end CompleteLoopBorrowTree

#print axioms CompleteLoopBorrowTree.lift_zero
#print axioms CompleteLoopBorrowTree.zero_is_core
#print axioms CompleteLoopBorrowTree.ain_lift
#print axioms CompleteLoopBorrowTree.cN_lift
#print axioms CompleteLoopBorrowTree.cN_liftV
#print axioms CompleteLoopBorrowTree.LoanOK.bef_nonneg
#print axioms CompleteLoopBorrowTree.low_pos
#print axioms CompleteLoopBorrowTree.wage_low
#print axioms CompleteLoopBorrowTree.ret_mem
#print axioms CompleteLoopBorrowTree.lift_low
#print axioms CompleteLoopBorrowTree.numsL_mem
#print axioms CompleteLoopBorrowTree.coef_nonneg
#print axioms CompleteLoopBorrowTree.incL_le
#print axioms CompleteLoopBorrowTree.eats_pos
#print axioms CompleteLoopBorrowTree.gainsL_pos
#print axioms CompleteLoopBorrowTree.splitL_gain
#print axioms CompleteLoopBorrowTree.muL_pos
#print axioms CompleteLoopBorrowTree.owe_le
#print axioms CompleteLoopBorrowTree.investL_gain
#print axioms CompleteLoopBorrowTree.votesL_of_slopes
#print axioms CompleteLoopBorrowTree.house_lift
#print axioms CompleteLoopBorrowTree.heldL_workers
#print axioms CompleteLoopBorrowTree.mix_loan
#print axioms CompleteLoopBorrowTree.mixL_floor
#print axioms CompleteLoopBorrowTree.heldL_exists
#print axioms CompleteLoopBorrowTree.voteEqL_hold_iff
#print axioms CompleteLoopBorrowTree.fast_floor
#print axioms CompleteLoopBorrowTree.votesL_range_pay
#print axioms CompleteLoopBorrowTree.votesL_range
#print axioms CompleteLoopBorrowTree.band_data
#print axioms CompleteLoopBorrowTree.loans_on_every_tree
#print axioms CompleteLoopBorrowTree.last_empty
#print axioms CompleteLoopBorrowTree.last_date_NEGATIVE
