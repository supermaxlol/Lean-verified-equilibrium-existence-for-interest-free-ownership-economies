/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopBorrowFloor

/-!
# A household that holds claims and loans with a fixed payment

This is a step for a comparison. The core has no loan with a fixed interest. On a finite tree a household
picks claims `a` and loans `d`. One unit of a loan costs `q n` goods at node `n` and pays one good at every
next node. `d` below zero is owed. What is due is at most `D n`, whatever the price.

Claims and loans can be two ways to the same meals. Then the best plan is not one plan. So the
household gets a small dislike of holding a loan, `κ * d ^ 2`, taken off its utility. No goods are used
up by it. It is a device of the proof and goes to zero later.

## PROVED

- `jb_best`: a best plan with claims and loans exists, and eats something at every node.
- `jb_cont`: it is one plan, and moves continuously with returns, incomes and the prices of loans.
- `claims_best`: with its loans held fixed, its claims are the best plan of the core's household whose income has
  the payments of the loans in it.
- `nobody_lends`: when one good for sure costs more than claims that bring as much at every next node,
  nobody lends.
- `nobody_owes`: at the price zero nobody owes.

## NEGATIVE

- `two_ways_NEGATIVE`: without the dislike there can be two best plans. When a loan pays what claims pay,
  one can be put in place of the other and all meals stay the same.

## Limits

- The tree is finite and curvature is above one.
- There is also a top `U n` on lending. In an equilibrium loans add up to zero, so it doesn't bind.
-/

namespace CompleteLoopFixedHouse

open Finset Filter Topology
open CompleteLoopTree CompleteLoopVoteTreeHouse CrraGeneralSigma CompleteLoopBorrowFloor
open CompleteLoopTreeRange (flat flat_eq crra_le_flat Btop_nonneg)

variable {Nd I : Type*}

/-- **Income with the payments of loans.** `d j n` is what `j` gets at every next node for what it lent
at `n`, below zero when it owes. The price of one unit is `q n`. -/
def yL (tr : CompleteLoopTree.Tree Nd) (q : Nd → ℝ) (d y : I → Nd → ℝ) (j : I) (n : Nd) : ℝ :=
  y j n + bef tr d j n - q n * d j n

/-- Meals under a plan of claims `x.1` and loans `x.2`. -/
def ct (E : TreeEcon Nd I) (r : Nd → ℝ) (y : I → Nd → ℝ) (q : Nd → ℝ) (j : I) (x : (Nd → ℝ) × (Nd → ℝ))
    (n : Nd) : ℝ := cN E r (yL E.tr q (fun _ => x.2) y) j x.1 n

/-- What was lent at the node before. -/
theorem ct_eq (E : TreeEcon Nd I) (r : Nd → ℝ) (y : I → Nd → ℝ) (q : Nd → ℝ) (j : I)
    (x : (Nd → ℝ) × (Nd → ℝ)) (n : Nd) : ct E r y q j x n
      = r n * ain E j x.1 n + y j n + bef E.tr (fun _ : I => x.2) j n - q n * x.2 n - x.1 n := by
  unfold ct cN yL; ring

/-- Returns, incomes and prices of loans. -/
abbrev Nums (Nd I : Type*) := ((Nd → ℝ) × (I → Nd → ℝ)) × (Nd → ℝ)

/-- The limits on loans: at most `D n` is due, and at most `U n` is lent. -/
def Loan (D U : Nd → ℝ) (d : Nd → ℝ) : Prop := ∀ n, -D n ≤ d n ∧ d n ≤ U n

/-- Plans within the limits, with claims at most `A`. -/
def Box (E : TreeEcon Nd I) (j : I) (D U : Nd → ℝ) (A : ℝ) : Set ((Nd → ℝ) × (Nd → ℝ)) :=
  {x | Limits E j x.1 ∧ (∀ n, x.1 n ≤ A) ∧ Loan D U x.2}

variable [Fintype Nd]

/-- Expected utility less the dislike of loans. -/
noncomputable def vJ (E : TreeEcon Nd I) (κ : ℝ) (j : I) (p : Nums Nd I) (x : (Nd → ℝ) × (Nd → ℝ)) : ℝ :=
  ∑ n, E.π j n * E.u j (ct E p.1.1 p.1.2 p.2 j x n) - κ * ∑ n, x.2 n ^ 2

/-- **A plan of claims and loans is best**, for the core's utility less the dislike of loans. -/
def BestJ (E : TreeEcon Nd I) (σ κ : ℝ) (D U : Nd → ℝ) (r : Nd → ℝ) (y : I → Nd → ℝ) (q : Nd → ℝ) (j : I)
    (x : (Nd → ℝ) × (Nd → ℝ)) : Prop :=
  Limits E j x.1 ∧ Loan D U x.2 ∧ (∀ n, 0 < ct E r y q j x n) ∧
    ∀ b, Limits E j b.1 → Loan D U b.2 → (∀ n, 0 < ct E r y q j b n) →
      ∑ n, E.π j n * crraUtility σ (ct E r y q j b n) - κ * ∑ n, b.2 n ^ 2
        ≤ ∑ n, E.π j n * crraUtility σ (ct E r y q j x n) - κ * ∑ n, x.2 n ^ 2

/-- The only best point of a compact set moves continuously. -/
theorem pick_cont {P X : Type*} [TopologicalSpace P] [TopologicalSpace X] (K : Set X) (hK : IsCompact K)
    (v : P → X → ℝ) (hv : Continuous fun z : P × X => v z.1 z.2) (S : Set P) (g : P → X)
    (g1 : ∀ p, g p ∈ K) (g2 : ∀ p, ∀ x ∈ K, v p x ≤ v p (g p))
    (g3 : ∀ p ∈ S, ∀ x ∈ K, (∀ x' ∈ K, v p x' ≤ v p x) → x = g p) : ContinuousOn g S := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun p0 => ?_
  exact argmax_value_continuousAt K hK (fun z : S × X => v z.1 z.2)
    (hv.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)) (fun z => z.2)
    continuous_snd (fun p => g p.1) (fun p => g1 p.1) (fun p => g2 p.1) (fun p => g3 p.1 p.2) p0

/-! ## Two ends for the price, and the claims alone -/

section Ends

variable {E : TreeEcon Nd I} {σ κ : ℝ} {D U : Nd → ℝ} {r : Nd → ℝ} {y : I → Nd → ℝ} {q : Nd → ℝ} {j : I}
  {x : (Nd → ℝ) × (Nd → ℝ)}

/-- **With the loans held fixed the claims are best (PROVED).** -/
theorem claims_best (h : BestJ E σ κ D U r y q j x) :
    BestN E σ r (yL E.tr q (fun _ => x.2) y) j x.1 :=
  ⟨h.1, h.2.2.1, fun b hb hc => by
    have := h.2.2.2 (b, x.2) hb h.2.1 hc
    exact (sub_le_sub_iff_right _).mp this⟩

omit [Fintype Nd] in
theorem crra_strict (hσ : 0 < σ) (hσ1 : σ ≠ 1) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    crraUtility σ a < crraUtility σ b := by
  obtain ⟨h3, h4⟩ := crra_supergradient_general hσ hσ1 (ha.trans hab)
  have := h4 _ ha
  nlinarith

omit [Fintype Nd] in
/-- Changing the plan at one node changes meals there and at the next nodes. -/
theorem ct_change [DecidableEq Nd] (n : Nd) (u v : ℝ) (m : Nd) :
    ct E r y q j (fun k => x.1 k + if k = n then u else 0, fun k => x.2 k + if k = n then v else 0) m
      = ct E r y q j x m + (if E.tr.par m = some n then r m * u + v else 0)
        - if m = n then q n * v + u else 0 := by
  rw [ct_eq, ct_eq]
  have h1 : ain E j (fun k => x.1 k + if k = n then u else 0) m
      = ain E j x.1 m + if E.tr.par m = some n then u else 0 := by
    unfold ain
    rcases E.tr.par m with _ | i
    · simp
    · simp only [Option.some.injEq]
  have h2 : bef E.tr (fun _ : I => fun k => x.2 k + if k = n then v else 0) j m
      = bef E.tr (fun _ : I => x.2) j m + if E.tr.par m = some n then v else 0 := by
    unfold bef
    rcases E.tr.par m with _ | i
    · simp
    · simp only [Option.some.injEq]
  simp only [h1, h2]
  by_cases hm : m = n
  · subst hm
    split_ifs <;> ring
  · simp only [hm, ↓reduceIte]
    split_ifs <;> ring

/-- **At a high price nobody lends (PROVED).** `w` claims bring at least one good at every next node. When
one good for sure costs as much as `w` claims or more, who lends can hold claims in its place. -/
theorem nobody_lends (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hπ : ∀ n, 0 < E.π j n) (hκ : 0 < κ)
    (h : BestJ E σ κ D U r y q j x) {n : Nd} (hD : 0 ≤ D n) (hU : 0 ≤ U n) (hop : E.κ n ≠ 0) {w : ℝ} (hw : 0 ≤ w)
    (hd : 0 ≤ 1 - E.dep) (hq : w ≤ q n) (hr : ∀ c, E.tr.par c = some n → 1 ≤ r c * w) : x.2 n ≤ 0 := by
  classical
  by_contra hlt
  push Not at hlt
  set b : (Nd → ℝ) × (Nd → ℝ) := (fun k => x.1 k + if k = n then w * x.2 n else 0,
    fun k => x.2 k + if k = n then -x.2 n else 0) with hb
  have hw0 : 0 ≤ w * x.2 n := mul_nonneg hw hlt.le
  have hbL : Limits E j b.1 := fun k => by
    refine ⟨?_, fun hk => ?_⟩
    · have := (h.1 k).1
      simp only [hb]; split_ifs <;> linarith
    · have h1 : k ≠ n := fun e => hop (e ▸ hk)
      have h2 := (h.1 k).2 hk
      have h3 : ain E j x.1 k ≤ ain E j b.1 k := by
        unfold ain
        rcases E.tr.par k with _ | i
        · exact le_rfl
        · simp only [hb]; split_ifs <;> linarith
      have := mul_le_mul_of_nonneg_left h3 hd
      simp only [hb, h1, ↓reduceIte, add_zero] at this ⊢
      linarith
  have hbd : ∀ k, b.2 k = if k = n then 0 else x.2 k := fun k => by
    simp only [hb]
    split_ifs with e
    · rw [e]; ring
    · ring
  have hbl : Loan D U b.2 := fun k => by
    rw [hbd]
    split_ifs with e
    · rw [e]; exact ⟨by linarith, hU⟩
    · exact h.2.1 k
  have hc : ∀ m, ct E r y q j x m ≤ ct E r y q j b m := fun m => by
    rw [hb, ct_change]
    have h1 : 0 ≤ if E.tr.par m = some n then r m * (w * x.2 n) + -x.2 n else 0 := by
      split_ifs with e
      · have := mul_le_mul_of_nonneg_right (hr m e) hlt.le; linarith
      · exact le_rfl
    have h2 : (if m = n then q n * -x.2 n + w * x.2 n else 0) ≤ 0 := by
      split_ifs
      · have := mul_le_mul_of_nonneg_right hq hlt.le; linarith
      · exact le_rfl
    linarith
  have h2 := h.2.2.2 b hbL hbl fun m => (h.2.2.1 m).trans_le (hc m)
  have h3 : ∑ m, E.π j m * crraUtility σ (ct E r y q j x m)
      ≤ ∑ m, E.π j m * crraUtility σ (ct E r y q j b m) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by
      rcases (hc k).eq_or_lt with g | g
      · rw [g]
      · exact (crra_strict hσ hσ1 (h.2.2.1 k) g).le) (hπ k).le
  have h4 : ∑ m, b.2 m ^ 2 < ∑ m, x.2 m ^ 2 :=
    sum_lt_sum (fun k _ => by
      rw [hbd]; split_ifs
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      · exact le_rfl) ⟨n, mem_univ n, by
        rw [hbd, ite_eq_left rfl, zero_pow two_ne_zero]; exact pow_pos hlt 2⟩
  have := mul_lt_mul_of_pos_left h4 hκ
  linarith

/-- **At the price zero nobody owes (PROVED).** Who owes gets nothing now and pays later. -/
theorem nobody_owes (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hπ : ∀ n, 0 < E.π j n) (hκ : 0 < κ)
    (h : BestJ E σ κ D U r y q j x) {n : Nd} (hD : 0 ≤ D n) (hU : 0 ≤ U n) (hq : q n = 0) : 0 ≤ x.2 n := by
  classical
  by_contra hlt
  push Not at hlt
  set b : (Nd → ℝ) × (Nd → ℝ) := (fun k => x.1 k + if k = n then 0 else 0,
    fun k => x.2 k + if k = n then -x.2 n else 0) with hb
  have hb1 : b.1 = x.1 := by funext k; simp [hb]
  have hbd : ∀ k, b.2 k = if k = n then 0 else x.2 k := fun k => by
    simp only [hb]
    split_ifs with e
    · rw [e]; ring
    · ring
  have hbl : Loan D U b.2 := fun k => by
    rw [hbd]
    split_ifs with e
    · rw [e]; exact ⟨by linarith, hU⟩
    · exact h.2.1 k
  have hc : ∀ m, ct E r y q j x m ≤ ct E r y q j b m := fun m => by
    rw [hb, ct_change, hq]
    split_ifs <;> linarith
  have h2 := h.2.2.2 b (hb1 ▸ h.1) hbl fun m => (h.2.2.1 m).trans_le (hc m)
  have h3 : ∑ m, E.π j m * crraUtility σ (ct E r y q j x m)
      ≤ ∑ m, E.π j m * crraUtility σ (ct E r y q j b m) :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by
      rcases (hc k).eq_or_lt with g | g
      · rw [g]
      · exact (crra_strict hσ hσ1 (h.2.2.1 k) g).le) (hπ k).le
  have h4 : ∑ m, b.2 m ^ 2 < ∑ m, x.2 m ^ 2 :=
    sum_lt_sum (fun k _ => by
      rw [hbd]; split_ifs
      · rw [zero_pow two_ne_zero]; exact sq_nonneg _
      · exact le_rfl) ⟨n, mem_univ n, by
        rw [hbd, ite_eq_left rfl]
        have := pow_pos (neg_pos.mpr hlt) 2
        linarith [neg_sq (x.2 n)]⟩
  have := mul_lt_mul_of_pos_left h4 hκ
  linarith

omit [Fintype Nd] in
/-- **NEGATIVE: without the dislike there are two best plans (PROVED).** At one node `w` claims bring just one good
at every next node and cost what a loan of one good costs. Then any part of the loan can be put into claims,
and all meals stay the same. -/
theorem two_ways_NEGATIVE [DecidableEq Nd] {n : Nd} {w : ℝ} (hq : q n = w)
    (hr : ∀ c, E.tr.par c = some n → r c * w = 1) (v : ℝ) (m : Nd) :
    ct E r y q j (fun k => x.1 k + if k = n then w * v else 0, fun k => x.2 k + if k = n then -v else 0) m
      = ct E r y q j x m := by
  rw [ct_change, hq]
  have h1 : (if E.tr.par m = some n then r m * (w * v) + -v else 0) = 0 := by
    split_ifs with e
    · rw [← mul_assoc, hr m e]; ring
    · rfl
  rw [h1]
  split_ifs <;> ring

end Ends

/-! ## The best plan, and its continuity -/

section Best

variable [Fintype I]

/-- **The range of the numbers.** Returns and incomes as for the core's household, and prices of loans between
zero and `Q`. -/
def NumQ (Nd I : Type*) [Fintype I] (ybar Rb Yb Q : ℝ) : Set (Nums Nd I) :=
  {p | p.1 ∈ Num Nd I ybar Rb Yb ∧ ∀ n, 0 ≤ p.2 n ∧ p.2 n ≤ Q}

/-- **What the box has to hold.** `D` and `U` are not negative and at most `Db` and `Ub`, and the top on claims is
above all that a household can have. -/
structure BoxOK (E : TreeEcon Nd I) (D U : Nd → ℝ) (Rb Yb Q Db Ub A : ℝ) : Prop where
  D_nonneg : ∀ n, 0 ≤ D n
  D_le : ∀ n, D n ≤ Db
  U_nonneg : ∀ n, 0 ≤ U n
  U_le : ∀ n, U n ≤ Ub
  top : ∀ n, Btop Rb (Yb + Ub + Q * Db) E.K0 (E.tr.rank n) ≤ A

variable {E : TreeEcon Nd I} {δ Λ ybar Rb Yb Q Db Ub A κ : ℝ} {D U : Nd → ℝ} {j : I}

omit [Fintype Nd] [Fintype I] in
theorem box_compact (A : ℝ) : IsCompact (Box E j D U A) := by
  have h1 : IsCompact ((Set.pi Set.univ fun _ : Nd => Set.Icc (0 : ℝ) A) ×ˢ
      Set.pi Set.univ fun n : Nd => Set.Icc (-D n) (U n)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hain : ∀ n, Continuous fun x : (Nd → ℝ) × (Nd → ℝ) => ain E j x.1 n := fun n => by
    unfold ain
    rcases E.tr.par n with _ | m
    · exact continuous_const
    · exact (continuous_apply m).comp continuous_fst
  have hf : ∀ n, Continuous fun x : (Nd → ℝ) × (Nd → ℝ) => x.1 n := fun n =>
    (continuous_apply n).comp continuous_fst
  have h2 : IsClosed (⋂ n, {x : (Nd → ℝ) × (Nd → ℝ) | E.κ n = 0 → x.1 n ≤ (1 - E.dep) * ain E j x.1 n}) :=
    isClosed_iInter fun n => by
      by_cases hk : E.κ n = 0
      · simp only [hk, true_implies]
        exact isClosed_le (hf n) (continuous_const.mul (hain n))
      · simp only [hk, false_implies, Set.ofPred_true, isClosed_univ]
  refine (h1.inter_right h2).of_isClosed_subset ?_ fun x hx => ⟨⟨fun n _ => ⟨(hx.1 n).1, hx.2.1 n⟩,
    fun n _ => hx.2.2 n⟩, Set.mem_iInter.mpr fun n => (hx.1 n).2⟩
  have : Box E j D U A = ((Set.pi Set.univ fun _ : Nd => Set.Icc (0 : ℝ) A) ×ˢ
      Set.pi Set.univ fun n : Nd => Set.Icc (-D n) (U n)) ∩
      ⋂ n, {x : (Nd → ℝ) × (Nd → ℝ) | E.κ n = 0 → x.1 n ≤ (1 - E.dep) * ain E j x.1 n} := by
    ext x
    constructor
    · exact fun hx => ⟨⟨fun n _ => ⟨(hx.1 n).1, hx.2.1 n⟩, fun n _ => hx.2.2 n⟩,
        Set.mem_iInter.mpr fun n => (hx.1 n).2⟩
    · rintro ⟨⟨g1, g2⟩, g3⟩
      exact ⟨fun n => ⟨(g1 n trivial).1, Set.mem_iInter.mp g3 n⟩, fun n => (g1 n trivial).2,
        fun n => g2 n trivial⟩
  rw [this]
  exact h1.isClosed.inter h2

omit [Fintype Nd] [Fintype I] in
theorem ct_cont (E : TreeEcon Nd I) (j : I) (n : Nd) :
    Continuous fun z : Nums Nd I × ((Nd → ℝ) × (Nd → ℝ)) => ct E z.1.1.1 z.1.1.2 z.1.2 j z.2 n := by
  simp only [ct_eq]
  have h1 : Continuous fun z : Nums Nd I × ((Nd → ℝ) × (Nd → ℝ)) => ain E j z.2.1 n := by
    unfold ain
    rcases E.tr.par n with _ | m
    · exact continuous_const
    · fun_prop
  have h2 : Continuous fun z : Nums Nd I × ((Nd → ℝ) × (Nd → ℝ)) => bef E.tr (fun _ : I => z.2.2) j n := by
    unfold bef
    rcases E.tr.par n with _ | m
    · exact continuous_const
    · fun_prop
  fun_prop

omit [Fintype I] in
theorem vJ_cont (hu : ∀ j, Continuous (E.u j)) (κ : ℝ) (j : I) :
    Continuous fun z : Nums Nd I × ((Nd → ℝ) × (Nd → ℝ)) => vJ E κ j z.1 z.2 := by
  unfold vJ
  refine (continuous_finsetSum _ fun n _ => continuous_const.mul ((hu j).comp (ct_cont E j n))).sub ?_
  fun_prop

theorem zero_in (H : NHyp E δ Λ ybar) (b : BoxOK E D U Rb Yb Q Db Ub A) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
    (hQ : 0 ≤ Q) [Nonempty Nd] : ((fun _ => 0, fun _ => 0) : (Nd → ℝ) × (Nd → ℝ)) ∈ Box E j D U A := by
  obtain ⟨n0⟩ := ‹Nonempty Nd›
  have hY : 0 ≤ Yb + Ub + Q * Db := by
    have := (b.U_nonneg n0).trans (b.U_le n0)
    have := mul_nonneg hQ ((b.D_nonneg n0).trans (b.D_le n0))
    linarith
  have hA : 0 ≤ A := (Btop_nonneg hRb hY H.K0_nonneg _).trans (b.top n0)
  refine ⟨fun n => ⟨le_rfl, fun _ => mul_nonneg (sub_nonneg.mpr H.dep_le) ?_⟩, fun _ => hA,
    fun n => ⟨neg_nonpos.mpr (b.D_nonneg n), b.U_nonneg n⟩⟩
  unfold ain
  rcases E.tr.par n with _ | m
  · exact H.F0_nonneg j
  · exact le_rfl

/-- **The best plan with claims and loans.** -/
theorem exists_jb (H : NHyp E δ Λ ybar) (b : BoxOK E D U Rb Yb Q Db Ub A) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
    (hQ : 0 ≤ Q) [Nonempty Nd] (κ : ℝ) (j : I) (p : Nums Nd I) :
    ∃ x ∈ Box E j D U A, ∀ x' ∈ Box E j D U A, vJ E κ j p x' ≤ vJ E κ j p x := by
  have hc : Continuous fun x => vJ E κ j p x :=
    (vJ_cont H.u_cont κ j).comp (Continuous.prodMk continuous_const continuous_id)
  obtain ⟨s, hs, hmax⟩ := (box_compact (E := E) (j := j) (D := D) (U := U) A).exists_isMaxOn
    ⟨_, zero_in H b hRb hYb hQ⟩ hc.continuousOn
  exact ⟨s, hs, fun s' hs' => hmax hs'⟩

/-- **Meals never fall below the floor (PROVED).** -/
theorem jb_floor (H : NHyp E δ Λ ybar) (hδ : 0 < δ) (hκ : 0 ≤ κ) {p : Nums Nd I} (hp : p ∈ NumQ Nd I ybar Rb Yb Q)
    {x : (Nd → ℝ) × (Nd → ℝ)} (hx : vJ E κ j p (fun _ => 0, fun _ => 0) ≤ vJ E κ j p x) (n : Nd) :
    δ ≤ ct E p.1.1 p.1.2 p.2 j x n := by
  by_contra hlt
  push Not at hlt
  rcases H.floor with h0 | ⟨h1, h2⟩
  · exact absurd h0 hδ.ne'
  have h3 : ∀ m, ybar ≤ ct E p.1.1 p.1.2 p.2 j (fun _ => 0, fun _ => 0) m := fun m => by
    rw [ct_eq]
    have g1 : 0 ≤ ain E j (fun _ => 0) m := by
      unfold ain
      rcases E.tr.par m with _ | i
      · exact H.F0_nonneg j
      · exact le_rfl
    have g2 : bef E.tr (fun _ : I => fun _ => (0 : ℝ)) j m = 0 := by
      unfold bef; rcases E.tr.par m with _ | i <;> rfl
    simp only [g2]
    linarith [mul_nonneg (hp.1.1 m).1 g1, hp.1.2.1 j m]
  have h4 : (∑ m, E.π j m) * E.u j ybar ≤ vJ E κ j p (fun _ => 0, fun _ => 0) := by
    unfold vJ
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, mul_zero, sub_zero]
    rw [sum_mul]
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (H.u_mono j (h3 m)) (H.π_pos j m).le
  have h5 : vJ E κ j p x ≤ E.π j n * E.u j δ + ((∑ m, E.π j m) - E.π j n) * Λ := by
    unfold vJ
    have g1 : 0 ≤ κ * ∑ m, x.2 m ^ 2 := mul_nonneg hκ (sum_nonneg fun m _ => sq_nonneg _)
    classical
    rw [← add_sum_erase univ _ (mem_univ n), ← add_sum_erase univ (E.π j) (mem_univ n), add_sub_cancel_left,
      sum_mul]
    have g2 := mul_le_mul_of_nonneg_left (H.u_mono j hlt.le) (H.π_pos j n).le
    have g3 : ∑ m ∈ univ.erase n, E.π j m * E.u j (ct E p.1.1 p.1.2 p.2 j x m)
        ≤ ∑ m ∈ univ.erase n, E.π j m * Λ :=
      sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h1 j _) (H.π_pos j m).le
    linarith
  linarith [h2 j n]

omit [Fintype Nd] [Fintype I] in
theorem ct_mid (r : Nd → ℝ) (y : I → Nd → ℝ) (q : Nd → ℝ) (x x' : (Nd → ℝ) × (Nd → ℝ)) (n : Nd) :
    ct E r y q j (fun n => (x.1 n + x'.1 n) / 2, fun n => (x.2 n + x'.2 n) / 2) n
      = (ct E r y q j x n + ct E r y q j x' n) / 2 := by
  simp only [ct_eq]
  unfold ain bef
  rcases E.tr.par n with _ | m <;> ring

omit [Fintype Nd] [Fintype I] in
/-- The same meals and the same loans need the same claims. -/
theorem claims_of_meals {r : Nd → ℝ} {y : I → Nd → ℝ} {q : Nd → ℝ} {x x' : (Nd → ℝ) × (Nd → ℝ)}
    (hc : ∀ n, ct E r y q j x n = ct E r y q j x' n) (hd : x.2 = x'.2) : x = x' := by
  refine Prod.ext (funext fun n => ?_) hd
  refine Tree.induction E.tr (fun n => x.1 n = x'.1 n) (fun n hn => ?_) (fun n m hn ih => ?_) n
  · have h1 := hc n
    rw [ct_eq, ct_eq, hd] at h1
    have h2 : ain E j x.1 n = ain E j x'.1 n := by unfold ain; rw [hn]
    rw [h2] at h1; linarith
  · have h1 := hc n
    rw [ct_eq, ct_eq, hd] at h1
    have h2 : ain E j x.1 n = ain E j x'.1 n := by unfold ain; rw [hn]; exact ih
    rw [h2] at h1; linarith

/-- **There is one best plan (PROVED).** -/
theorem jb_unique (H : NHyp E δ Λ ybar) (hδ : 0 < δ) (hκ : 0 < κ) (b : BoxOK E D U Rb Yb Q Db Ub A)
    (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb) (hQ : 0 ≤ Q) [Nonempty Nd]
    {p : Nums Nd I} (hp : p ∈ NumQ Nd I ybar Rb Yb Q) {x x' : (Nd → ℝ) × (Nd → ℝ)}
    (hx : x ∈ Box E j D U A) (hx' : x' ∈ Box E j D U A)
    (h : ∀ w ∈ Box E j D U A, vJ E κ j p w ≤ vJ E κ j p x)
    (h' : ∀ w ∈ Box E j D U A, vJ E κ j p w ≤ vJ E κ j p x') : x = x' := by
  have h0 := zero_in (j := j) H b hRb hYb hQ
  have f := jb_floor H hδ hκ.le hp (h _ h0)
  have f' := jb_floor H hδ hκ.le hp (h' _ h0)
  have he : vJ E κ j p x = vJ E κ j p x' := le_antisymm (h' _ hx) (h _ hx')
  set m : (Nd → ℝ) × (Nd → ℝ) := (fun n => (x.1 n + x'.1 n) / 2, fun n => (x.2 n + x'.2 n) / 2) with hm
  have hmB : m ∈ Box E j D U A := by
    refine ⟨fun n => ⟨?_, fun hk => ?_⟩, fun n => ?_, fun n => ⟨?_, ?_⟩⟩
    · have := (hx.1 n).1; have := (hx'.1 n).1
      show 0 ≤ (x.1 n + x'.1 n) / 2; linarith
    · have h1 := (hx.1 n).2 hk
      have h2 := (hx'.1 n).2 hk
      have h3 : ain E j m.1 n = (ain E j x.1 n + ain E j x'.1 n) / 2 := by
        unfold ain
        rcases E.tr.par n with _ | i
        · show E.F0 j = (E.F0 j + E.F0 j) / 2; ring
        · rfl
      rw [h3]
      show (x.1 n + x'.1 n) / 2 ≤ _; linarith
    · have := hx.2.1 n; have := hx'.2.1 n
      show (x.1 n + x'.1 n) / 2 ≤ A; linarith
    · have := (hx.2.2 n).1; have := (hx'.2.2 n).1
      show _ ≤ (x.2 n + x'.2 n) / 2; linarith
    · have := (hx.2.2 n).2; have := (hx'.2.2 n).2
      show (x.2 n + x'.2 n) / 2 ≤ _; linarith
  have hmid := h m hmB
  set c := fun n => ct E p.1.1 p.1.2 p.2 j x n with hc
  set c' := fun n => ct E p.1.1 p.1.2 p.2 j x' n with hc'
  have hu : ∀ n, (E.u j (c n) + E.u j (c' n)) / 2 ≤ E.u j ((c n + c' n) / 2) ∧
      (c n ≠ c' n → (E.u j (c n) + E.u j (c' n)) / 2 < E.u j ((c n + c' n) / 2)) := fun n => by
    have hs : c n ≠ c' n → (E.u j (c n) + E.u j (c' n)) / 2 < E.u j ((c n + c' n) / 2) := fun hne => by
      have g := (H.u_sconc j).2 (f n) (f' n) hne (show (0 : ℝ) < 1 / 2 by norm_num)
        (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
      simp only [smul_eq_mul] at g
      rw [show (1 : ℝ) / 2 * ct E p.1.1 p.1.2 p.2 j x n + 1 / 2 * ct E p.1.1 p.1.2 p.2 j x' n
        = (c n + c' n) / 2 by simp only [hc, hc']; ring] at g
      have : (E.u j (c n) + E.u j (c' n)) / 2 = 1 / 2 * E.u j (c n) + 1 / 2 * E.u j (c' n) := by ring
      rw [this]; exact g
    refine ⟨?_, hs⟩
    by_cases hne : c n = c' n
    · rw [hne]
      exact le_of_eq (by rw [show (c' n + c' n) / 2 = c' n by ring]; ring)
    · exact (hs hne).le
  have hvm : vJ E κ j p m = ∑ n, E.π j n * E.u j ((c n + c' n) / 2)
      - κ * ∑ n, ((x.2 n + x'.2 n) / 2) ^ 2 := by
    unfold vJ
    congr 1
    exact sum_congr rfl fun n _ => by rw [hm, ct_mid]
  have hsum : (vJ E κ j p x + vJ E κ j p x') / 2 = ∑ n, E.π j n * ((E.u j (c n) + E.u j (c' n)) / 2)
      - κ * ∑ n, (x.2 n ^ 2 + x'.2 n ^ 2) / 2 := by
    unfold vJ
    simp only [← sum_div, sum_add_distrib, mul_div_assoc', mul_add]
    ring
  have hsq : ∀ n, ((x.2 n + x'.2 n) / 2) ^ 2 ≤ (x.2 n ^ 2 + x'.2 n ^ 2) / 2 := fun n => by
    nlinarith [sq_nonneg (x.2 n - x'.2 n)]
  have k1 : ∑ n, E.π j n * ((E.u j (c n) + E.u j (c' n)) / 2) ≤ ∑ n, E.π j n * E.u j ((c n + c' n) / 2) :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hu n).1 (H.π_pos j n).le
  have k2 := mul_le_mul_of_nonneg_left (sum_le_sum fun n (_ : n ∈ univ) => hsq n) hκ.le
  have hcc : ∀ n, c n = c' n := fun n => by
    by_contra hne
    have := sum_lt_sum (fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hu i).1 (H.π_pos j i).le)
      ⟨n, mem_univ n, mul_lt_mul_of_pos_left ((hu n).2 hne) (H.π_pos j n)⟩
    linarith
  have hdd : x.2 = x'.2 := by
    funext n
    by_contra hne
    have h1 : ((x.2 n + x'.2 n) / 2) ^ 2 < (x.2 n ^ 2 + x'.2 n ^ 2) / 2 := by
      have := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
      nlinarith
    have := mul_lt_mul_of_pos_left (sum_lt_sum (fun i (_ : i ∈ univ) => hsq i) ⟨n, mem_univ n, h1⟩) hκ
    linarith
  exact claims_of_meals hcc hdd

/-- What a household can have in claims. -/
theorem claims_le (H : NHyp E δ Λ ybar) (b : BoxOK E D U Rb Yb Q Db Ub A) (hRb : 0 ≤ Rb)
    {p : Nums Nd I} (hp : p ∈ NumQ Nd I ybar Rb Yb Q) {x : (Nd → ℝ) × (Nd → ℝ)} (hl : Limits E j x.1)
    (hd : Loan D U x.2) (hc : ∀ n, 0 < ct E p.1.1 p.1.2 p.2 j x n) (n : Nd) : x.1 n ≤ A := by
  have hy : ∀ n, p.1.2 j n ≤ Yb := fun n =>
    (single_le_sum (f := fun i => p.1.2 i n) (fun i _ => H.ybar_pos.le.trans (hp.1.2.1 i n))
      (mem_univ j)).trans (hp.1.2.2 n)
  have hF : E.F0 j ≤ E.K0 := by
    rw [← H.F0_sum]; exact single_le_sum (f := E.F0) (fun i _ => H.F0_nonneg i) (mem_univ j)
  have hstep : ∀ n X, 0 ≤ ain E j x.1 n → ain E j x.1 n ≤ X →
      x.1 n ≤ Rb * X + (Yb + Ub + Q * Db) := fun n X h0 hX => by
    have h1 := hc n
    rw [ct_eq] at h1
    have h2 : bef E.tr (fun _ : I => x.2) j n ≤ Ub := by
      unfold bef
      rcases E.tr.par n with _ | i
      · exact (b.U_nonneg n).trans (b.U_le n)
      · exact (hd i).2.trans (b.U_le i)
    have h3 : -(p.2 n * x.2 n) ≤ Q * Db := by
      have g1 := mul_le_mul_of_nonneg_left (show -x.2 n ≤ Db by linarith [(hd n).1, b.D_le n]) (hp.2 n).1
      have g2 := mul_le_mul_of_nonneg_right (hp.2 n).2 ((b.D_nonneg n).trans (b.D_le n))
      linarith
    have h4 := mul_le_mul_of_nonneg_right (hp.1.1 n).2 h0
    have h5 := mul_le_mul_of_nonneg_left hX hRb
    linarith [hy n]
  refine le_trans ?_ (b.top n)
  refine Tree.induction E.tr (fun n => x.1 n ≤ Btop Rb (Yb + Ub + Q * Db) E.K0 (E.tr.rank n))
    (fun n hn => ?_) (fun n m hn ih => ?_) n
  · have h1 : ain E j x.1 n = E.F0 j := by unfold ain; rw [hn]
    rw [E.tr.rank_root n hn]
    exact hstep n E.K0 (h1 ▸ H.F0_nonneg j) (h1 ▸ hF)
  · have h1 : ain E j x.1 n = x.1 m := by unfold ain; rw [hn]
    rw [E.tr.rank_par n m hn]
    exact hstep n _ (h1 ▸ (hl m).1) (h1 ▸ ih)

/-- The best plan with claims and loans, picked. -/
noncomputable def jb (H : NHyp E δ Λ ybar) (b : BoxOK E D U Rb Yb Q Db Ub A) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
    (hQ : 0 ≤ Q) [Nonempty Nd] (κ : ℝ) (j : I) (p : Nums Nd I) : (Nd → ℝ) × (Nd → ℝ) :=
  Classical.choose (exists_jb H b hRb hYb hQ κ j p)

variable (H : NHyp E δ Λ ybar) (b : BoxOK E D U Rb Yb Q Db Ub A) (hRb : 0 ≤ Rb) (hYb : 0 ≤ Yb)
    (hQ : 0 ≤ Q) [Nonempty Nd]

theorem jb_mem (κ : ℝ) (j : I) (p : Nums Nd I) : jb H b hRb hYb hQ κ j p ∈ Box E j D U A :=
  (Classical.choose_spec (exists_jb H b hRb hYb hQ κ j p)).1

theorem jb_max (κ : ℝ) (j : I) (p : Nums Nd I) :
    ∀ x' ∈ Box E j D U A, vJ E κ j p x' ≤ vJ E κ j p (jb H b hRb hYb hQ κ j p) :=
  (Classical.choose_spec (exists_jb H b hRb hYb hQ κ j p)).2

/-- **The best plan is best for the core's utility (PROVED)**, among all plans that keep the limits and eat
something at every node. -/
theorem jb_best (hδ : 0 < δ) (hκ : 0 < κ) {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hu : E.u j = flat σ δ)
    {p : Nums Nd I} (hp : p ∈ NumQ Nd I ybar Rb Yb Q) :
    BestJ E σ κ D U p.1.1 p.1.2 p.2 j (jb H b hRb hYb hQ κ j p) := by
  have hm := jb_mem H b hRb hYb hQ κ j p
  have hmx := jb_max H b hRb hYb hQ κ j p
  have hf := jb_floor H hδ hκ.le hp (hmx _ (zero_in H b hRb hYb hQ))
  refine ⟨hm.1, hm.2.2, fun n => hδ.trans_le (hf n), fun x hx hl hc => ?_⟩
  have h1 := hmx x ⟨hx, claims_le H b hRb hp hx hl hc, hl⟩
  have h2 : ∑ n, E.π j n * crraUtility σ (ct E p.1.1 p.1.2 p.2 j x n)
      ≤ ∑ n, E.π j n * E.u j (ct E p.1.1 p.1.2 p.2 j x n) :=
    sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (by rw [hu]; exact crra_le_flat hσ hσ1 δ (hc n))
      (H.π_pos j n).le
  have h3 : ∑ n, E.π j n * E.u j (ct E p.1.1 p.1.2 p.2 j (jb H b hRb hYb hQ κ j p) n)
      = ∑ n, E.π j n * crraUtility σ (ct E p.1.1 p.1.2 p.2 j (jb H b hRb hYb hQ κ j p) n) :=
    sum_congr rfl fun n _ => by rw [hu, flat_eq (hf n)]
  unfold vJ at h1
  linarith

/-- **The best plan moves continuously (PROVED)** with returns, incomes and prices of loans together. -/
theorem jb_cont (hδ : 0 < δ) (hκ : 0 < κ) (j : I) :
    ContinuousOn (jb H b hRb hYb hQ κ j) (NumQ Nd I ybar Rb Yb Q) := by
  have g3 : ∀ p ∈ NumQ Nd I ybar Rb Yb Q, ∀ x ∈ Box E j D U A,
      (∀ x' ∈ Box E j D U A, vJ E κ j p x' ≤ vJ E κ j p x) → x = jb H b hRb hYb hQ κ j p :=
    fun p hp x hx hmx => jb_unique H hδ hκ b hRb hYb hQ hp hx (jb_mem H b hRb hYb hQ κ j p) hmx
      (jb_max H b hRb hYb hQ κ j p)
  exact pick_cont _ (box_compact A) (vJ E κ j) (vJ_cont H.u_cont κ j) _ (jb H b hRb hYb hQ κ j) (jb_mem H b hRb hYb hQ κ j) (jb_max H b hRb hYb hQ κ j) g3

end Best

end CompleteLoopFixedHouse

#print axioms CompleteLoopFixedHouse.ct_eq
#print axioms CompleteLoopFixedHouse.claims_best
#print axioms CompleteLoopFixedHouse.crra_strict
#print axioms CompleteLoopFixedHouse.ct_change
#print axioms CompleteLoopFixedHouse.nobody_lends
#print axioms CompleteLoopFixedHouse.nobody_owes
#print axioms CompleteLoopFixedHouse.two_ways_NEGATIVE
#print axioms CompleteLoopFixedHouse.box_compact
#print axioms CompleteLoopFixedHouse.ct_cont
#print axioms CompleteLoopFixedHouse.vJ_cont
#print axioms CompleteLoopFixedHouse.zero_in
#print axioms CompleteLoopFixedHouse.exists_jb
#print axioms CompleteLoopFixedHouse.jb_floor
#print axioms CompleteLoopFixedHouse.ct_mid
#print axioms CompleteLoopFixedHouse.claims_of_meals
#print axioms CompleteLoopFixedHouse.jb_unique
#print axioms CompleteLoopFixedHouse.claims_le
#print axioms CompleteLoopFixedHouse.jb_mem
#print axioms CompleteLoopFixedHouse.jb_max
#print axioms CompleteLoopFixedHouse.jb_best
#print axioms CompleteLoopFixedHouse.pick_cont
#print axioms CompleteLoopFixedHouse.jb_cont
