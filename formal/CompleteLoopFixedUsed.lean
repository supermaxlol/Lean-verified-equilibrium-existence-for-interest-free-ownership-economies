/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopFixedForever
import CompleteLoopLongShareRisk
import CompleteLoopLongShareWorkers
import CompleteLoopOutcomes

/-!
# With unlike patience somebody owes, again and again

This goes with `CompleteLoopFixedForever`, a comparison with loans at a fixed interest. There it is shown that an
equilibrium is there, but not that anybody owes in it.

## PROVED

- `somebody_owes`: two households work, may both owe, and differ in patience. There is a number `N` for the economy.
  In **every** equilibrium with loans in the band, after every node, somebody owes within `N` dates, if
  financing stays open there. Shocks, levies and votes go on as in the core, and curvature may differ.
- `loans_go_on`: from primitives. There is `ε > 0` such that with financing always open and all limits up to `ε` there is a vote
  equilibrium with no last date in which debts never stop coming, after any history.
- `price_at_zero`: a household that may owe, and neither owes nor lends, values a sure unit at the next date just at its price.
- `eats_floor`, `eats_top`: meals lie between a floor and a top that name no date.
- `owes_witness`: yearly numbers, a levy of 1% or 2% with even chances, two workers of patience `0.96` and `0.94`.
- `no_limit_NEGATIVE`: in the same economy with the limits at zero there is an equilibrium in which nobody ever owes. So the
  condition that both may owe cannot be dropped.

## Why it is so

Say nobody owes on a long stretch. Loans add up to zero, so nobody lends either. Then both households agree with
the price at every node. The less patient one must then become hungrier against the other at a fixed rate, along
some path of shocks. Meals lie between a floor and a top, so this cannot last.

## Limits

- OPEN: when all who may owe have the same patience. Unlike luck may still lead to loans, but that is not shown here.
- It is not said who owes, or how much. The less patient household need not be the one at every node.
- `N` depends on the economy. It is not worked out.
- Both households work. An owner without pay may owe nothing here, since limits go with labour.
-/

namespace CompleteLoopFixedUsed

open Finset Filter Topology
open CompleteLoopTree CompleteLoopTreeInf CompleteLoopVoteTree CompleteLoopVoteTreeHouse CrraGeneralSigma
  CompleteLoopNodeRange CompleteLoopVoteTreeRange CompleteLoopTreeRange CompleteLoopVoteTreeCut
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)
open CompleteLoopAmendForever (below_rank)
open CompleteLoopBorrowFloor CompleteLoopBorrowTree CompleteLoopBorrowForever CompleteLoopFixedLoan
  CompleteLoopFixedHouse CompleteLoopFixedCatch CompleteLoopFixedForever CompleteLoopLongShareRisk

universe u

variable {S : Type u} {I κ J : Type*} [Fintype S] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c M ch m0 : ℝ} {k : ℕ} {z : Plan (IHist S)} {q : IHist S → ℝ} {s a d : I → IHist S → ℝ}

/-- An equilibrium with loans gives best plans, with what is due as the limit. -/
theorem best_of_vote (h : AllocX W s c q z a d) (j : I) :
    BestX W c z q (fun n => s j n / q n) j (a j) (d j) := by
  have hp : ∀ (e : IHist S → ℝ), LoanPlan W s q (fun _ => e) j ↔
      ∀ n, -(s j n / q n) ≤ e n ∧ (¬ W.kap n ≠ 0 → e n = 0) := fun e => by
    refine forall_congr' fun n => and_congr ?_ (by rw [not_not])
    rw [← neg_div, div_le_iff₀ (h.price n), mul_comm]
  have hval : ∀ (b : IHist S → ℝ) (e : I → IHist S → ℝ),
      (∀ n, 0 < cN (W.house c) (W.r c z) (yF q e (W.y c z)) j b n) → ∀ N, valN (W.at c z (yF q e (W.y c z))) 0 j b N
        = dsum N fun n => (W.house c).π j n * crraUtility (W.σ j)
          (ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (b, e j) n) :=
    fun b e hb N => dsum_congr fun n _ => (congrArg _ (crraE_eq (hb n))).trans (by rw [cN_ct]; rfl)
  refine ⟨h.limits j, (hp (d j)).1 (h.loans j), fun n => by rw [← cN_ct]; exact h.pos j n,
    fun b e h1 h2 h3 ε hε => ?_⟩
  have h4 : ∀ n, 0 < cN (W.house c) (W.r c z) (yF q (fun _ => e) (W.y c z)) j b n := fun n => by
    rw [cN_ct]; exact h3 n
  filter_upwards [h.best j b (fun _ => e) h1 ((hp e).2 h2) h4 ε hε] with N hN
  rwa [hval _ _ h4, hval _ _ (h.pos j)] at hN

/-- **A price that both sides agree on (PROVED).** Where a household may owe and does neither owe nor lend, the price of a
loan is what a sure unit at the next date is worth to it. -/
theorem price_at_zero [Nonempty S] {D : IHist S → ℝ} {j : I} {x : (IHist S → ℝ) × (IHist S → ℝ)} (hσ : 1 < W.σ j)
    (hB : BestX W c z q D j x.1 x.2) {n : IHist S} (hop : W.kap n ≠ 0) (hD : 0 < D n) (hd : x.2 n = 0) :
    q n * ((W.house c).π j n * ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j x n ^ (-W.σ j))
      = ∑ t, (W.house c).π j (ich n t) * ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j x (ich n t) ^ (-W.σ j) := by
  classical
  set C := ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j x with hC
  have hpos : ∀ m, 0 < C m := hB.2.2.1
  set f : ℝ → ℝ := fun t => (W.house c).π j n * crraUtility (W.σ j) (C n - q n * t)
    + ∑ v, (W.house c).π j (ich n v) * crraUtility (W.σ j) (C (ich n v) + t) with hf
  have hder : HasDerivAt f ((W.house c).π j n * (C n ^ (-W.σ j) * -q n)
      + ∑ v, (W.house c).π j (ich n v) * C (ich n v) ^ (-W.σ j)) 0 := by
    refine HasDerivAt.add ?_ (HasDerivAt.fun_sum fun v _ => ?_)
    · have h1 : HasDerivAt (fun t => C n - q n * t) (-q n) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (q n)).const_sub (C n)
      have h2 := HasDerivAt.comp (0 : ℝ) (by
        simpa using CompleteLoopTreeRange.crra_deriv hσ.ne' (show 0 < C n - q n * 0 by simpa using hpos n)) h1
      exact h2.const_mul ((W.house c).π j n)
    · have h1 : HasDerivAt (fun t => C (ich n v) + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
      have h2 := HasDerivAt.comp (0 : ℝ) (by
        simpa using CompleteLoopTreeRange.crra_deriv hσ.ne' (show 0 < C (ich n v) + 0 by simpa using hpos _)) h1
      simpa using h2.const_mul ((W.house c).π j (ich n v))
  have hmax : IsLocalMax f 0 := by
    have e1 : ∀ᶠ t in 𝓝 (0 : ℝ), -D n < t := lt_mem_nhds (by linarith)
    have e2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < C n - q n * t :=
      (show Continuous fun t => C n - q n * t by fun_prop).continuousAt.eventually_const_lt (by simpa using hpos n)
    have e3 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ v, 0 < C (ich n v) + t := eventually_all.2 fun v =>
      (show Continuous fun t => C (ich n v) + t by fun_prop).continuousAt.eventually_const_lt (by simpa using hpos _)
    filter_upwards [e1, e2, e3] with t h1 h2 h3
    have hkey := fun m => ct_change (E := W.house c) (r := W.r c z) (y := fun _ => W.y c z j) (q := q) (j := j)
      (x := x) n 0 t m
    simp only [mul_zero, zero_add, add_zero, ite_self] at hkey
    have hne : ∀ v, ich n v ≠ n := fun v e => by
      have := congrArg Sigma.fst e; simp [ich] at this
    have hnp : ¬ (W.house c).tr.par n = some n := fun e => by
      have : n.1 = n.1 + 1 := (itree S).rank_par n n e
      omega
    have k1 : ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (x.1, fun k => x.2 k + if k = n then t else 0) n
        = C n - q n * t := by
      rw [hkey, ite_eq_right hnp, ite_eq_left rfl, add_zero]
    have k2 : ∀ v, ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (x.1, fun k => x.2 k + if k = n then t else 0)
        (ich n v) = C (ich n v) + t := fun v => by
      rw [hkey, ite_eq_left (show (W.house c).tr.par (ich n v) = some n from ipar_ich _ _), ite_eq_right (hne v), sub_zero]
    have k3 : ∀ m, m ≠ n → ipar m ≠ some n → ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j
        (x.1, fun k => x.2 k + if k = n then t else 0) m = C m := fun m h4 h5 => by
      rw [hkey, ite_eq_right (show ¬ (W.house c).tr.par m = some n from h5), ite_eq_right h4, add_zero, sub_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN, hNn⟩ := ((hB.2.2.2 x.1 (fun k => x.2 k + if k = n then t else 0) hB.1 (fun m => by
        have := hB.2.1 m
        by_cases hm : m = n
        · subst hm; simp only [↓reduceIte, hd, zero_add]
          exact ⟨h1.le, fun h0 => absurd hop h0⟩
        · simp only [hm, ↓reduceIte, add_zero]; exact this) (fun m => by
        by_cases h4 : m = n
        · rw [h4, k1]; exact h2
        · by_cases h5 : ipar m = some n
          · obtain ⟨v, rfl⟩ := ich_of_par h5
            rw [k2]; exact h3 v
          · rw [k3 m h4 h5]; exact hpos m) ε hε).and (eventually_gt_atTop (n.1 + 1))).exists
    rw [← sub_le_iff_le_add', ← dsum_sub, CompleteLoopVoteTreeCut.dsum_two hNn _ fun m h4 h5 => by
      rw [k3 m h4 h5]; exact sub_self _] at hN
    simp only [k1, k2, sum_sub_distrib] at hN
    simp only [hf, mul_zero, sub_zero, add_zero]
    linarith
  have := hmax.hasDerivAt_eq_zero hder
  linarith

/-- **A floor for meals (PROVED).** Where financing is open and nothing is owed on the way in, a household with pay of at
least `g` after every history eats at least a floor that names no date and no price. It could stop and live on pay. -/
theorem eats_floor (ho : InfOK W lbar k) (hr : ∀ n, 0 ≤ W.r c z n) {D : IHist S → ℝ} (hD : ∀ n, 0 ≤ D n) {j : I}
    {x : (IHist S → ℝ) × (IHist S → ℝ)}
    (hβ : 0 < W.P.β j) (hβ1 : W.P.β j < 1) (hσ : 1 < W.σ j) (hF : 0 ≤ (W.house c).F0 j)
    (hB : BestX W c z q D j x.1 x.2) {g : ℝ} (hg : 0 < g) (hy : ∀ n, g ≤ W.y c z j n) {n : IHist S}
    (hop : W.kap n ≠ 0) (hin : 0 ≤ bef (itree S) (fun _ : I => x.2) j n) :
    ((1 - W.P.β j) / g ^ (1 - W.σ j)) ^ (1 / (W.σ j - 1))
      ≤ ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j x n := by
  classical
  have hs : 0 < W.σ j - 1 := by linarith
  have hg' : 0 < g ^ (1 - W.σ j) := Real.rpow_pos_of_pos hg _
  have hb1 : 0 < 1 - W.P.β j := by linarith
  set C := ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j x with hC
  set b := turn n 0 x.1 x.1 with hb
  set e := turn n 0 x.2 x.2 with he
  set C' := ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (b, e) with hC'
  have hπ : ∀ m, 0 < (W.house c).π j m := fun m => mul_pos (pow_pos hβ _) (ho.pr_pos m)
  have hbl : Limits (W.house c) j b := turn_limits le_rfl (fun m => (hB.1 m).1) (fun m _ => (hB.1 m).2) hB.1
    fun h0 => absurd h0 hop
  have hbef : ∀ m, bef (itree S) (fun _ : I => e) j m = if After n m then 0 else bef (itree S) (fun _ : I => x.2) j m :=
    fun m => by
      unfold bef
      rcases hm : (itree S).par m with _ | i
      · simp
      · show e i = _
        split_ifs with ha
        · obtain ⟨i', h1, h2⟩ := after_par ha
          obtain rfl : i = i' := Option.some.inj (hm.symm.trans h1)
          rw [he, turn_in (h2.elim (fun e => e ▸ Below.refl) fun e => e.1), zero_mul]
        · refine turn_out (fun hi => ha ⟨hi.step hm, fun e => ?_⟩) _ _ _
          exact par_not_below (e ▸ hm) hi
  have hain0 : 0 ≤ ain (W.house c) j x.1 n := by
    unfold ain
    rcases (W.house c).tr.par n with _ | i
    · exact hF
    · exact (hB.1 i).1
  have hout : ∀ m, ¬ Below (itree S) n m → C' m = C m := fun m hm => by
    rw [hC', hC, ct_eq, ct_eq]
    show _ + bef (itree S) (fun _ : I => e) j m - _ - _ = _ + bef (itree S) (fun _ : I => x.2) j m - _ - _
    rw [hbef, ite_eq_right fun h : After n m => hm h.1]
    simp only [hb, he]
    rw [turn_out hm, turn_out hm]
    congr 4
    rcases hp : (itree S).par m with _ | i
    · unfold ain; rw [show (W.house c).tr.par m = none from hp]
    · rw [ain_par hp, ain_par hp, turn_out fun hi => hm (hi.step hp)]
  have haft : ∀ m, After n m → g ≤ C' m := fun m hm => by
    rw [hC', ct_eq]
    show _ ≤ _ + bef (itree S) (fun _ : I => e) j m - _ - _
    rw [hbef, ite_eq_left hm]
    simp only [hb, he]
    rw [turn_in hm.1, turn_in hm.1, turn_after hm]
    linarith [hy m]
  have hnow : g ≤ C' n := by
    rw [hC', ct_eq]
    show _ ≤ _ + bef (itree S) (fun _ : I => e) j n - _ - _
    rw [hbef, ite_eq_right fun h : After n n => h.2 rfl]
    simp only [hb, he]
    rw [turn_in Below.refl, turn_in Below.refl, turn_ain]
    linarith [hy n, mul_nonneg (hr n) hain0]
  have hall : ∀ m, 0 < C' m := fun m => by
    by_cases hm : Below (itree S) n m
    · by_cases h1 : m = n
      · rw [h1]; exact hg.trans_le hnow
      · exact hg.trans_le (haft m ⟨hm, h1⟩)
    · rw [hout m hm]; exact hB.2.2.1 m
  set A := W.P.β j ^ n.1 * W.pr n with hA
  have hA0 : 0 < A := mul_pos (pow_pos hβ _) (ho.pr_pos n)
  have key : A * C n ^ (1 - W.σ j) ≤ A * (g ^ (1 - W.σ j) / (1 - W.P.β j)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := (compare_meals (c := c) ho hβ hσ (x := C) (x' := C') (low := fun _ => g) n hout
      (fun m hm => ⟨hg, haft m hm⟩) (ε := ε) (by
        filter_upwards [hB.2.2.2 b e hbl (fun m => by
          rw [he]
          by_cases hm : Below (itree S) n m
          · rw [turn_in hm, zero_mul]; exact ⟨neg_nonpos.mpr (hD m), fun _ => rfl⟩
          · rw [turn_out hm]; exact hB.2.1 m) hall (ε / (W.σ j - 1)) (div_pos hε hs)] with N hN
        change dsum N (fun m => (W.house c).π j m * crraUtility (W.σ j) (C' m))
          ≤ dsum N (fun m => (W.house c).π j m * crraUtility (W.σ j) (C m)) + _ at hN
        rw [utility_sum, utility_sum] at hN
        have h1 := mul_le_mul_of_nonneg_left hN hs.le
        have h2 : (W.σ j - 1) * (1 / (W.σ j - 1)) = 1 := mul_one_div_cancel hs.ne'
        have h3 : (W.σ j - 1) * (ε / (W.σ j - 1)) = ε := mul_div_cancel₀ _ hs.ne'
        rw [mul_add, mul_sub, mul_sub, ← mul_assoc _ (1 / (W.σ j - 1)), ← mul_assoc _ (1 / (W.σ j - 1)), h2, h3] at h1
        linarith)).exists
    have h1 : 0 ≤ aft n N (fun m => W.P.β j ^ m.1 * W.pr m * C m ^ (1 - W.σ j)) := by
      have := aft_mono (n := n) (N := N) (f := fun _ => 0) fun m _ =>
        mul_nonneg (hπ m).le (Real.rpow_nonneg (hB.2.2.1 m).le (1 - W.σ j))
      refine le_trans (le_of_eq ?_) this
      unfold aft dsum; simp
    have h2 : aft n N (fun m => W.P.β j ^ m.1 * W.pr m * g ^ (1 - W.σ j))
        ≤ g ^ (1 - W.σ j) * (A * (W.P.β j / (1 - W.P.β j))) := by
      rw [show (fun m : IHist S => W.P.β j ^ m.1 * W.pr m * g ^ (1 - W.σ j))
        = fun m => g ^ (1 - W.σ j) * (W.P.β j ^ m.1 * W.pr m) from funext fun m => mul_comm _ _, aft_mul]
      exact mul_le_mul_of_nonneg_left (aft_disc ho hβ1 hβ n N) hg'.le
    have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hg hnow (by linarith : 1 - W.σ j ≤ 0)) hA0.le
    have h4 : A * (g ^ (1 - W.σ j) / (1 - W.P.β j))
        = A * g ^ (1 - W.σ j) + g ^ (1 - W.σ j) * (A * (W.P.β j / (1 - W.P.β j))) := by
      field_simp; ring
    rw [h4]
    linarith
  have h5 := le_of_mul_le_mul_left key hA0
  have := meal_low (B := g ^ (1 - W.σ j) / (1 - W.P.β j)) hσ one_pos (hB.2.2.1 n) (by rw [one_mul]; exact h5)
  rwa [one_div_div] at this

/-- **A top for meals (PROVED).** It names no date. -/
theorem eats_top (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hzB : z ∈ ZBox (W.full c) M ch)
    (hx : ∑ j, W.x0 j = 1) (hℓ : ∑ j, W.ℓ j = 1) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0)
    (hband : ∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) (h : AllocX W s c q z a d) (j : I) (n : IHist S) :
    ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a j, d j) n
      ≤ RbV (W.full c) m0 M * M + W.prod.ω * W.prod.top M := by
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hnp := (nums_hold_plain (V := W.full c) (ψ := fun _ => m0) (M := M) (z := z) hr').1
  have hkp := kN_plain (V := W.full c) hr'
  have h1 := (ret_mem hfull hzB hm0 (fun n => kFl_ge hfull hmK n) n)
  have h2 := kN_mem hfull z n
  have h3 := kN_pos hfull z n
  rw [hnp] at h1
  rw [hkp] at h2 h3
  have h4 : ∑ i, W.y c z i n ≤ W.prod.ω * W.prod.top M := by
    have e : ∀ i, W.y c z i n = W.lab i n * wgN (W.full c) (hold (fun _ => m0) M) z n := fun i => by
      show (nums (W.full c) plain z).2 i n = _
      rw [← hnp]; rfl
    simp only [e]
    rw [← sum_mul, W.keep.lab_sum hℓ n, one_mul]
    have g1 := split_pos hfull hzB n
    have g2 : z n 2 ≤ 1 := ((hzB n).2.2.1.2.trans (W.keep.hi_le n)).trans hfull.thi_le_one
    have g3 := mul_nonneg (sub_nonneg.2 g2) (hfull.lam_nonneg n)
    exact mul_le_mul (sub_le_self _ g3) (yN_le_top hfull hzB n) (yN_pos hfull hzB n).le hfull.mreg.ω_pos.le
  have h5 : W.r c z n * kN (W.full c) plain z n ≤ RbV (W.full c) m0 M * M :=
    mul_le_mul h1.2 h2.2 h3.le (RbV_nonneg hfull hm0)
  have h6 := goods_same (c := c) (q := q) h.loans_clear hx h.clear n
  rw [← cN_ct (y := W.y c z) (d := d)]
  refine (single_le_sum (f := fun i => cN (W.house c) (W.r c z) (yF q d (W.y c z)) i (a i) n)
    (fun i _ => (h.pos i n).le) (mem_univ j)).trans ?_
  rw [h6]
  linarith [(hband n).1]

/-- **Somebody owes (PROVED).** Two households work, and one is more patient. There is a number `N` for the economy. Take
any vote equilibrium with fixed loans in the band, any node, and the `N` dates after it. If financing stays open there
and both may owe, then somebody owes at one of those nodes. Curvature may differ. -/
theorem somebody_owes [Nonempty S] (hb : VoteBase W.toVData lbar) (ho : InfOK W lbar k)
    (hfull : VHypT (W.full c) lbar M ch (fun _ => m0)) (hm0 : 0 < m0) (hmK : m0 ≤ W.P.K0) {i p : I}
    (hi : 0 < W.ℓ i) (hp : 0 < W.ℓ p) (hβ : W.P.β i < W.P.β p) :
    ∃ N : ℕ, ∀ (s : I → IHist S → ℝ) (z : Plan (IHist S)) (q : IHist S → ℝ) (a d : I → IHist S → ℝ),
      AllocX W s c q z a d → (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) → z ∈ ZBox (W.full c) M ch → (∀ j n, 0 ≤ s j n) →
      ∀ n0 : IHist S, (∀ n, Below (itree S) n0 n → n.1 ≤ n0.1 + N → W.kap n ≠ 0 ∧ 0 < s i n ∧ 0 < s p n) →
      ∃ n, Below (itree S) n0 n ∧ n.1 ≤ n0.1 + N ∧ ∃ j, d j n < 0 := by
  classical
  obtain ⟨wl, hwl, hwX⟩ := CompleteLoopBorrowZero.wage_floor hfull
  have hlq := W.keep.lq_pos
  set g : I → ℝ := fun j => W.lq * W.ℓ j * wl with hg
  set fl : I → ℝ := fun j => ((1 - W.P.β j) / g j ^ (1 - W.σ j)) ^ (1 / (W.σ j - 1)) with hfl
  set tp := RbV (W.full c) m0 M * M + W.prod.ω * W.prod.top M with htp
  have hg0 : ∀ j, 0 < W.ℓ j → 0 < g j := fun j h => mul_pos (mul_pos hlq h) hwl
  have hf0 : ∀ j, 0 < W.ℓ j → 0 < fl j := fun j h =>
    Real.rpow_pos_of_pos (div_pos (sub_pos.2 (hb.β_lt_one j)) (Real.rpow_pos_of_pos (hg0 j h) _)) _
  have hβi := hb.reg.β_pos i
  set ρ := W.P.β p / W.P.β i with hρ
  have hρ1 : 1 < ρ := (one_lt_div hβi).2 hβ
  set X := fl i ^ (-W.σ i) * fl p ^ (-W.σ p) / (tp ^ (-W.σ i) * tp ^ (-W.σ p)) with hX
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt X hρ1
  refine ⟨N + 1, fun s z q a d h hband hzB hs0 n0 hst => ?_⟩
  by_contra hno
  push Not at hno
  have hr' : ∀ n, Inner (W.full c) n → m0 ≤ z n 0 ∧ z n 0 ≤ M := fun n _ => hband n
  have hnp := (nums_hold_plain (V := W.full c) (ψ := fun _ => m0) (M := M) (z := z) hr').1
  have hr : ∀ n, 0 ≤ W.r c z n := fun n => by
    have h1 := (ret_mem hfull hzB hm0 (fun n => kFl_ge hfull hmK n) n).1
    rw [hnp] at h1; exact (sub_nonneg.mpr hb.reg.δ_le_one).trans h1
  have hy : ∀ j n, g j ≤ W.y c z j n := fun j n => by
    have h1 := wage_low hfull hzB n
    have h2 : (W.full c).lab j n * wgN (W.full c) (hold (fun _ => m0) M) z n = W.y c z j n := by
      show (nums (W.full c) (hold (fun _ => m0) M) z).2 j n = _
      rw [hnp]; rfl
    rw [← h2]
    refine mul_le_mul (W.keep.lab_low j n) ?_ hwl.le (lab_nonneg hfull j n)
    have h3 := hwX n
    linarith [hwl]
  have hB := fun j => best_of_vote h j
  -- nobody lends either
  have hz : ∀ n, Below (itree S) n0 n → n.1 ≤ n0.1 + (N + 1) → ∀ j, d j n = 0 := fun n h1 h2 j =>
    (sum_eq_zero_iff_of_nonneg fun i _ => hno n h1 h2 i).1 (h.loans_clear n) j (mem_univ j)
  set C : I → IHist S → ℝ := fun j => ct (W.house c) (W.r c z) (fun _ => W.y c z j) q j (a j, d j) with hC
  set m : I → IHist S → ℝ := fun j n => C j n ^ (-W.σ j) with hm
  have hCp : ∀ j n, 0 < C j n := fun j => (hB j).2.2.1
  have hmp : ∀ j n, 0 < m j n := fun j n => Real.rpow_pos_of_pos (hCp j n) _
  -- one step
  have step : ∀ n, Below (itree S) n0 n → n.1 ≤ n0.1 + (N + 1) →
      ∃ v, ρ * m i n * m p (ich n v) ≤ m i (ich n v) * m p n := fun n h1 h2 => by
    obtain ⟨h3, h4, h5⟩ := hst n h1 h2
    have key : ∀ j, 0 < s j n → q n * W.pr n * m j n = W.P.β j * ∑ v, W.pr (ich n v) * m j (ich n v) := fun j hj => by
      have e1 := price_at_zero (x := (a j, d j)) (hb.σ_gt_one j) (hB j) h3 (div_pos hj (h.price n)) (hz n h1 h2 j)
      have e2 : ∀ v, (W.house c).π j (ich n v) * C j (ich n v) ^ (-W.σ j)
          = W.P.β j ^ n.1 * (W.P.β j * (W.pr (ich n v) * m j (ich n v))) := fun v => by
        show W.P.β j ^ (n.1 + 1) * W.pr (ich n v) * _ = _
        rw [pow_succ]; ring
      have e3 : q n * (W.P.β j ^ n.1 * W.pr n * m j n)
          = ∑ v, W.P.β j ^ n.1 * (W.P.β j * (W.pr (ich n v) * m j (ich n v))) :=
        e1.trans (sum_congr rfl fun v _ => e2 v)
      rw [← mul_sum, ← mul_sum] at e3
      refine mul_left_cancel₀ (pow_pos (hb.reg.β_pos j) n.1).ne' ?_
      rw [← e3]; ring
    by_contra hall
    push Not at hall
    have e1 : (∑ v, W.pr (ich n v) * m i (ich n v)) * m p n < ρ * m i n * ∑ v, W.pr (ich n v) * m p (ich n v) := by
      rw [sum_mul, mul_sum]
      refine sum_lt_sum_of_nonempty univ_nonempty fun v _ => ?_
      have := mul_lt_mul_of_pos_left (hall v) (ho.pr_pos (ich n v))
      linarith
    have e2 := mul_lt_mul_of_pos_left e1 hβi
    have e3 : W.P.β i * (ρ * m i n * ∑ v, W.pr (ich n v) * m p (ich n v))
        = m i n * (W.P.β p * ∑ v, W.pr (ich n v) * m p (ich n v)) := by
      rw [hρ]; field_simp
    rw [e3, ← key p h5, ← mul_assoc, ← key i h4] at e2
    linarith
  -- one path
  have path : ∀ t, t ≤ N → ∀ n1, Below (itree S) n0 n1 → n1.1 = n0.1 + 1 → ∃ n, Below (itree S) n0 n ∧
      After n0 n ∧ n.1 = n0.1 + 1 + t ∧ ρ ^ t * m i n1 * m p n ≤ m i n * m p n1 := by
    intro t
    induction t with
    | zero =>
      intro _ n1 h1 h2
      exact ⟨n1, h1, ⟨h1, fun e => by rw [e] at h2; omega⟩, h2, by simp⟩
    | succ t ih =>
      intro ht n1 h1 h2
      obtain ⟨n, g1, -, g3, g4⟩ := ih (by omega) n1 h1 h2
      obtain ⟨v, hv⟩ := step n g1 (by omega)
      have g5 : Below (itree S) n0 (ich n v) := g1.step (ipar_ich n v)
      have g6 : (ich n v).1 = n.1 + 1 := rfl
      refine ⟨ich n v, g5, ⟨g5, fun e => by rw [e] at g6; omega⟩, by omega, ?_⟩
      have g7 := mul_le_mul_of_nonneg_left g4 (mul_pos (zero_lt_one.trans hρ1) (hmp p (ich n v))).le
      have g8 := mul_le_mul_of_nonneg_right hv (hmp p n1).le
      refine le_of_mul_le_mul_right ?_ (hmp p n)
      rw [pow_succ]
      linarith
  set n1 := ich n0 (Classical.arbitrary S) with hn1
  have b1 : Below (itree S) n0 n1 := Below.refl.step (ipar_ich n0 _)
  obtain ⟨n, g1, g2, g3, g4⟩ := path N le_rfl n1 b1 rfl
  have a1 : After n0 n1 := ⟨b1, fun e => by have : n1.1 = n0.1 + 1 := rfl; rw [e] at this; omega⟩
  have low : ∀ j, 0 < W.ℓ j → ∀ n, After n0 n → n.1 ≤ n0.1 + (N + 1) → m j n ≤ fl j ^ (-W.σ j) := fun j hj n h1 h2 => by
    refine Real.rpow_le_rpow_of_nonpos (hf0 j hj) ?_ (by linarith [hb.σ_gt_one j])
    refine eats_floor (x := (a j, d j)) ho hr (fun n => div_nonneg (hs0 j n) (h.price n).le) (hb.reg.β_pos j)
      (hb.β_lt_one j) (hb.σ_gt_one j) (mul_nonneg (hb.x0_nonneg j) hb.reg.K0_pos.le) (hB j) (hg0 j hj) (hy j)
      (hst n h1.1 h2).1 ?_
    obtain ⟨u, h3, h4⟩ := after_par h1
    have h5 : n.1 = u.1 + 1 := (itree S).rank_par n u h3
    unfold bef; rw [h3]
    exact (hz u (h4.elim (fun e => e ▸ Below.refl) fun e => e.1) (by omega) j).ge
  have htop : ∀ j n, C j n ≤ tp := fun j n => eats_top hfull hzB hb.x0_sum hb.ℓ_sum hm0 hmK hband h j n
  have htp0 : 0 < tp := (hCp i n).trans_le (htop i n)
  have high : ∀ j n, tp ^ (-W.σ j) ≤ m j n := fun j n =>
    Real.rpow_le_rpow_of_nonpos (hCp j n) (htop j n) (by linarith [hb.σ_gt_one j])
  have u1 := mul_le_mul (low i hi n g2 (by omega)) (low p hp n1 a1 (by show n0.1 + 1 ≤ _; omega)) (hmp p n1).le
    (Real.rpow_nonneg (hf0 i hi).le _)
  have t1 := Real.rpow_pos_of_pos htp0 (-W.σ i)
  have t2 := Real.rpow_pos_of_pos htp0 (-W.σ p)
  have u2 := mul_le_mul (high i n1) (high p n) t2.le (hmp i n1).le
  have u3 := mul_le_mul_of_nonneg_left u2 (pow_pos (zero_lt_one.trans hρ1) N).le
  rw [hX, div_lt_iff₀ (mul_pos t1 t2)] at hN
  linarith

/-! ## From primitives -/

/-- **Debts that never stop coming (PROVED).** Technology, patience and labour give `ε > 0`. Take any shocks, with
financing always open, and any limits on what is due up to `ε` times a household's least labour, above zero for two workers of
unlike patience. Then there is a vote equilibrium with fixed loans, and a number `N`, such that after every history somebody
owes within `N` dates. -/
theorem loans_go_on [Nonempty I] {D0 : VData I κ J} {lbar : ℝ} (hb : VoteBase D0 lbar) (k : ℕ)
    (hj : ∀ j, 0 < D0.ℓ j ∨ D0.P.β j * (1 - D0.P.δ) ^ (1 - D0.σ j) < 1) {i p : I} (hi : 0 < D0.ℓ i) (hp : 0 < D0.ℓ p)
    (hβ : D0.P.β i < D0.P.β p) :
    ∃ cT ε, 0 < cT ∧ 0 < ε ∧ ∀ (S : Type u) [Fintype S] [DecidableEq S] [Nonempty S] (W : VInf S I κ J),
      W.toVData = D0 → InfOK W lbar k → (∀ n, W.kap n ≠ 0) → ∀ D, DueOK W ε D → (∀ n, 0 < D i n ∧ 0 < D p n) →
      ∃ (N : ℕ) (z : Plan (IHist S)) (q : IHist S → ℝ) (a d : I → IHist S → ℝ),
        VoteEqX W (fun j n => q n * D j n) cT q z a d ∧
        ∀ n0, ∃ n, Below (itree S) n0 n ∧ n.1 ≤ n0.1 + N ∧ ∃ j, d j n < 0 := by
  obtain ⟨m0, M, cT, ch, ε, wl, h1, h2, h3, h4, -, -, H⟩ := fixed_small_data.{u} hb k hj
  refine ⟨cT, ε, h3, h4, fun S _ _ _ W hW h hop D l hD => ?_⟩
  obtain ⟨hfull, H'⟩ := H S W hW h
  subst hW
  obtain ⟨z, q, a, d, hv, -, -, h6, h7, -⟩ := H' D l
  obtain ⟨N, hN⟩ := somebody_owes hb h hfull h1 h2 hi hp hβ
  exact ⟨N, z, q, a, d, hv, fun n0 => hN _ z q a d hv.toAllocX h6 h7
    (fun j n => mul_nonneg (hv.price n).le (l.nonneg j n)) n0
    fun n _ _ => ⟨hop n, mul_pos (hv.price n) (hD n).1, mul_pos (hv.price n) (hD n).2⟩⟩

/-! ## A yearly economy with real shocks -/

section Witness

open CompleteLoopLongShareWorkers (pairP pairW pairW_base)
open CompleteLoopOutcomes (sizesW sizesW_ok)

/-- Two workers with the same labour and the same first claims, of patience `0.96` and `0.94`. After every history the
levy of the next date is 1% or 2% of output, with even chances. Financing stays open. -/
noncomputable def luckW : VInf Bool (Fin 2) (Fin 1) (Fin 1) :=
  { pairW.toVData with lam := sizesW.lam, kap := sizesW.kap, pr := sizesW.pr }

theorem luckW_base : VoteBase luckW.toVData (1 / 50) := pairW_base

theorem luckW_ok : InfOK luckW (1 / 50) 0 :=
  have h := sizesW_ok
  ⟨h.lam_nonneg, h.lam_le, h.open_or, h.rows, h.pr_pos, h.pr_root, h.pr_sum⟩

theorem luck_works (j : Fin 2) : luckW.ℓ j = 1 / 2 := rfl

/-- **Witness (PROVED).** The yearly economy has a vote equilibrium with loans at a fixed interest and no last date. The limits on what is
due are above zero, all loans are paid after every shock, and after every history somebody owes within `N` dates. -/
theorem owes_witness : ∃ (e c : ℝ) (N : ℕ) (z : Plan (IHist Bool)) (q : IHist Bool → ℝ) (a d : Fin 2 → IHist Bool → ℝ),
    0 < e ∧ 0 < c ∧ VoteEqX luckW (fun _ n => q n * e) c q z a d ∧
      ∀ n0, ∃ n, Below (itree Bool) n0 n ∧ n.1 ≤ n0.1 + N ∧ ∃ j, d j n < 0 := by
  have hℓ : ∀ j, 0 < luckW.ℓ j := fun j => by rw [luck_works]; norm_num
  obtain ⟨c, ε, hc, hε, H⟩ := loans_go_on.{0} luckW_base 0 (fun j => Or.inl (hℓ j)) (i := 1) (p := 0) (hℓ 1) (hℓ 0)
    (by show pairP.β 1 < pairP.β 0; norm_num [pairP])
  have hop : ∀ n, luckW.kap n ≠ 0 := fun n => by show (1 : ℝ) ≠ 0; norm_num
  obtain ⟨N, z, q, a, d, hv, h⟩ := H Bool luckW rfl luckW_ok hop (fun _ _ => ε / 2)
    { nonneg := fun _ _ => by linarith
      small := fun j n => by rw [luck_works]; show _ ≤ ε * (1 * (1 / 2)); linarith
      shut := fun n hn => absurd hn (hop n) } fun _ => ⟨half_pos hε, half_pos hε⟩
  exact ⟨ε / 2, c, N, z, q, a, d, half_pos hε, hc, hv, h⟩

/-- **NEGATIVE: not with limits at zero (PROVED).** The same economy, with the same patience and the same shocks, has an equilibrium
in which nobody owes after any history. The limits are zero there. -/
theorem no_limit_NEGATIVE : ∃ (c : ℝ) (z : Plan (IHist Bool)) (q : IHist Bool → ℝ) (a d : Fin 2 → IHist Bool → ℝ),
    luckW.P.β 1 < luckW.P.β 0 ∧ VoteEqX luckW (fun _ _ => 0) c q z a d ∧ ∀ j n, d j n = 0 := by
  have hℓ : ∀ j, 0 < luckW.ℓ j := fun j => by rw [luck_works]; norm_num
  obtain ⟨m0, M, c, ch, ε, -, -, hε, H⟩ := fixed_small_limits.{0} luckW_base 0 fun j => Or.inl (hℓ j)
  obtain ⟨z, q, a, d, hv, -⟩ := H Bool luckW rfl luckW_ok (fun _ _ => 0)
    { nonneg := fun _ _ => le_rfl
      small := fun j n => by rw [luck_works]; show _ ≤ ε * (1 * (1 / 2)); linarith
      shut := fun _ _ _ => rfl }
  simp only [mul_zero] at hv
  exact ⟨c, z, q, a, d, by show pairP.β 1 < pairP.β 0; norm_num [pairP], hv, limit_zero hv.toAllocX⟩

end Witness

end CompleteLoopFixedUsed

#print axioms CompleteLoopFixedUsed.best_of_vote
#print axioms CompleteLoopFixedUsed.price_at_zero
#print axioms CompleteLoopFixedUsed.eats_floor
#print axioms CompleteLoopFixedUsed.eats_top
#print axioms CompleteLoopFixedUsed.somebody_owes
#print axioms CompleteLoopFixedUsed.loans_go_on
#print axioms CompleteLoopFixedUsed.luckW_base
#print axioms CompleteLoopFixedUsed.luckW_ok
#print axioms CompleteLoopFixedUsed.owes_witness
#print axioms CompleteLoopFixedUsed.no_limit_NEGATIVE
