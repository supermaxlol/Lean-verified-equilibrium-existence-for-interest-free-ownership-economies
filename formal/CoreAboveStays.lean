/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreFirstCharter

/-!
# Who is above stays above

`CoreFirstCharter` needs owners who never work and workers who never save. Here everybody works, everybody may save, and all have the same patience.

## PROVED

- `above_stays`: two classes. It, `order_kept` and `step_strict` hold in an economy plain but for its ballot (`VInf.PlainButBallot`): only that labour does not differ by node is used, through `VInf.PlainButBallot.y`; the ballot's limits may differ by node. `claims_vote` and `heads_vote` still need the plain ballot, since they name its ends. The upper class starts with more claims for each unit of work. Then at every node everybody in it holds a larger part of all claims than of all work, and everybody else a
  smaller one. Real shocks, closures that shut financing, and the limit of no debt.
- `first_charter_working`, the main result. The upper class does at least half of the work and is less than half of the heads. Under votes by claims every vote leaves the levy on work, at every node, in every
  outcome that keeps the accounts. Under votes by heads every vote puts it on claims. The people, the technology, the shocks and the first claims are the same.
  An outcome that keeps the accounts (`Kept`) is a vote equilibrium with the core's node links. The core shows those links once an equilibrium stays in a band. Here they are part of the claim.
- `all_work_witness`: yearly numbers throughout, patience `0.94`. One household does 60% of the work and starts with 90% of all claims. Two do 20% each and start with 5% each.
- `order_kept`, `step_strict`: of two people, whoever has more claims for each unit of work keeps more.
- `left_is_worth`: whoever could carry one more claim expects at most a unit from it.

## How

If two people crossed at a node, let both take the mean of their two plans from there on, for each unit of work. Both can. Together they gain, because the two meals at that node come closer. So one of
them had a better plan.

## Limits

- **PARTIAL for the voting rule itself.** These are the votes on the split, one at each node, as in the core. Whether a group would also hold on to its own *rule* against a whole path of later splits is not
  shown. `CoreSellFirst.replan_NEGATIVE` shows that it fails when the group holds only a little more than its part of the work. `CoreGapHolds` has a gap that is enough, and `CoreBothKeep` has both charters at rest, each keeping its own rule.
- One patience and one curvature for all, and exactly two classes. With three classes the middle one may cross its part of the work. Not shown either way.
- The vote on new compute is not looked at. The two charters may differ there too.
- The result compares who pays the levy under the two charters. It does not compare how much each class owns under them.
- The result says who is above, not how far. It does not say that the gap grows (`CoreShareFormula`).
- The charter is given. Who writes it is not modelled.
-/

namespace CoreAboveStays

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf
  CompleteLoopNodeRange CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteNode
  CompleteLoopVoteTreeCut CrraGeneralSigma CorePriceWhenShut CoreFirstCharter
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)
open CorePartPrices (eatN)
open CoreOneWhenUnlike (odds below_up)

universe u

/-! ## Two meals, moved together -/

/-- **Two meals moved towards each other are worth more (PROVED).** `x` and `y` are meals with `y ≤ x`. Take `d` from what was above and give it to what was below. -/
theorem closer_better {σ x y d : ℝ} (hσ : 1 < σ) (hd : 0 < d) (hy : 0 < y - d) (hxy : y ≤ x) :
    crraUtility σ (x + d) + crraUtility σ (y - d) < crraUtility σ x + crraUtility σ y := by
  have hσ0 : 0 < σ := by linarith
  have sg := fun {b : ℝ} (hb : 0 < b) => crra_supergradient_general hσ0 hσ.ne' hb
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  have hm : 0 < y - d / 2 := by linarith
  have h1 := (sg hx0).2 _ (show 0 < x + d by linarith)
  have h2 := (sg hy0).2 _ hm
  have h3 := (sg hm).2 _ hy
  have h4 : x ^ (-σ) ≤ y ^ (-σ) := Real.rpow_le_rpow_of_nonpos hy0 hxy (by linarith)
  have h5 : y ^ (-σ) < (y - d / 2) ^ (-σ) := Real.rpow_lt_rpow_of_neg hm (by linarith) (by linarith)
  have h6 := mul_le_mul_of_nonneg_right h4 hd.le
  have h7 := mul_lt_mul_of_pos_right h5 (half_pos hd)
  linarith

/-- The mean of two meals, eaten twice, is worth at least the two. -/
theorem mean_better {σ x y : ℝ} (hσ : 1 < σ) (hx : 0 < x) (hy : 0 < y) :
    crraUtility σ x + crraUtility σ y ≤ 2 * crraUtility σ ((x + y) / 2) := by
  have h := crra_supergradient_general (show 0 < σ by linarith) hσ.ne' (show 0 < (x + y) / 2 by linarith)
  have h1 := h.2 _ hx
  have h2 := h.2 _ hy
  have e : ((x + y) / 2) ^ (-σ) * (x - (x + y) / 2) + ((x + y) / 2) ^ (-σ) * (y - (x + y) / 2) = 0 := by ring
  linarith

/-- Meals counted for each unit of work. -/
theorem per_work {σ l x : ℝ} (hσ : 1 < σ) (hl : 0 < l) (hx : 0 < x) :
    crraUtility σ (l * x) = l ^ (1 - σ) * crraUtility σ x + (l ^ (1 - σ) - 1) / (1 - σ) := by
  have h : 1 - σ ≠ 0 := by linarith
  unfold crraUtility
  rw [Real.mul_rpow hl.le hx.le]
  field_simp
  ring

/-! ## One step -/

section Step

variable {S : Type u} [Fintype S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- `i` holds at least as many claims for each unit of work as `j`: coming in, and carried out. -/
theorem step_order [W.PlainButBallot] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {i j : I} (hi : 0 < W.ℓ i) (hj : 0 < W.ℓ j)
    (hβ : W.P.β i = W.P.β j) (hσ : W.σ i = W.σ j) (hr : ∀ n, 0 ≤ W.r c z n) {n : IHist S}
    (hin : ain (W.house c) j (a j) n * W.ℓ i ≤ ain (W.house c) i (a i) n * W.ℓ j) : a j n * W.ℓ i ≤ a i n * W.ℓ j := by
  classical
  by_contra hlt
  push Not at hlt
  have hσ1 := b.σ_gt_one i
  set σ := W.σ i with hσd
  have hd : 0 ≤ 1 - W.P.δ := by linarith [b.δ_lt_one]
  -- claims and meals for each unit of work
  set p : I → IHist S → ℝ := fun x m => a x m / W.ℓ x with hp
  set A : I → IHist S → ℝ := fun x m => ain (W.house c) x (a x) m / W.ℓ x with hA
  set w : IHist S → ℝ := fun m => wgN (W.full c) plain z m with hw
  set av : IHist S → ℝ := fun m => (p i m + p j m) / 2 with hav
  set C : I → IHist S → ℝ := fun x m => cN (W.house c) (W.r c z) (W.y c z) x (a x) m / W.ℓ x with hC
  have hne : ∀ x, x = i ∨ x = j → 0 < W.ℓ x := by rintro x (rfl | rfl) <;> assumption
  have hCe : ∀ x, x = i ∨ x = j → ∀ m, C x m = W.r c z m * A x m + w m - p x m := fun x hx m => by
    have h1 := (hne x hx).ne'
    simp only [hC, hA, hp, hw]
    unfold cN
    rw [VInf.PlainButBallot.y]
    field_simp
  have hC0 : ∀ x, x = i ∨ x = j → ∀ m, 0 < C x m := fun x hx m => div_pos (h.pos x m) (hne x hx)
  have p1 : p i n < p j n := by
    show a i n / _ < a j n / _
    rw [div_lt_div_iff₀ hi hj]; exact hlt
  have A1 : A j n ≤ A i n := by
    show ain _ _ _ _ / _ ≤ ain _ _ _ _ / _
    rw [div_le_div_iff₀ hj hi]; exact hin
  -- both take the mean plan from `n` on
  set B : I → IHist S → ℝ := fun x m => if Below (itree S) n m then W.ℓ x * av m else a x m with hB
  have hBin : ∀ x, x = i ∨ x = j → ∀ m, ain (W.house c) x (B x) m
      = if Below (itree S) n m ∧ m ≠ n then W.ℓ x * ((A i m + A j m) / 2) else ain (W.house c) x (a x) m := fun x hx m => by
    rcases hpm : ipar m with _ | q
    · rw [CoreReads.ain_root hpm, CoreReads.ain_root hpm, ite_eq_right]
      rintro ⟨h1, h2⟩
      cases h1 with
      | refl => exact h2 rfl
      | step _ h3 => rw [show ipar m = some _ from h3] at hpm; cases hpm
    · rw [CoreReads.ain_next hpm, CoreReads.ain_next hpm]
      by_cases hm : Below (itree S) n m ∧ m ≠ n
      · rw [ite_eq_left hm]
        have h1 := below_up hm.1 hm.2 hpm
        simp only [hB, hA]
        rw [ite_eq_left h1, CoreReads.ain_next hpm, CoreReads.ain_next hpm]
      · rw [ite_eq_right hm]
        simp only [hB]
        rw [ite_eq_right fun h1 => hm ⟨.step h1 hpm, fun e => CompleteLoopLongShareRisk.par_not_below (e ▸ hpm) h1⟩]
  have pn : ∀ x m, 0 ≤ a x m := fun x m => (h.limits x m).1
  have p0 : ∀ x, x = i ∨ x = j → ∀ m, 0 ≤ p x m := fun x hx m => div_nonneg (pn x m) (hne x hx).le
  have shut : ∀ x, x = i ∨ x = j → ∀ m, W.kap m = 0 → p x m ≤ (1 - W.P.δ) * A x m := fun x hx m hm => by
    have h1 := (h.limits x m).2 hm
    show _ / _ ≤ _ * (_ / _)
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 (hne x hx).le
  have hlim : ∀ x, x = i ∨ x = j → Limits (W.house c) x (B x) := fun x hx m => by
    have hx0 := hne x hx
    refine ⟨?_, fun hm => ?_⟩
    · simp only [hB]
      split_ifs
      · exact mul_nonneg hx0.le (by simp only [hav]; linarith [p0 i (Or.inl rfl) m, p0 j (Or.inr rfl) m])
      · exact pn x m
    · rw [hBin x hx]
      have s1 := shut i (Or.inl rfl) m hm
      have s2 := shut j (Or.inr rfl) m hm
      show B x m ≤ (1 - W.P.δ) * _
      simp only [hB]
      by_cases h1 : Below (itree S) n m
      · rw [ite_eq_left h1]
        by_cases h2 : m = n
        · rw [ite_eq_right fun h3 => h3.2 h2]
          rw [h2] at s1 s2 ⊢
          have e : ain (W.house c) x (a x) n = W.ℓ x * A x n := (mul_div_cancel₀ _ hx0.ne').symm
          rw [e]
          have h3 : av n ≤ (1 - W.P.δ) * A x n := by
            have h4 := mul_le_mul_of_nonneg_left A1 hd
            simp only [hav]
            rcases hx with rfl | rfl <;> linarith
          calc _ ≤ W.ℓ x * ((1 - W.P.δ) * A x n) := mul_le_mul_of_nonneg_left h3 hx0.le
            _ = _ := by ring
        · rw [ite_eq_left ⟨h1, h2⟩]
          have h3 : av m ≤ (1 - W.P.δ) * ((A i m + A j m) / 2) := by simp only [hav]; linarith
          calc _ ≤ W.ℓ x * ((1 - W.P.δ) * ((A i m + A j m) / 2)) := mul_le_mul_of_nonneg_left h3 hx0.le
            _ = _ := by ring
      · rw [ite_eq_right h1, ite_eq_right fun h3 => h1 h3.1]
        exact (h.limits x m).2 hm
  -- the new meals
  set D : I → IHist S → ℝ := fun x m => if Below (itree S) n m then (if m = n then W.r c z n * A x n + w n - av n else (C i m + C j m) / 2) else C x m with hD
  have hcB : ∀ x, x = i ∨ x = j → ∀ m, cN (W.house c) (W.r c z) (W.y c z) x (B x) m = W.ℓ x * D x m := fun x hx m => by
    have hx0 := (hne x hx).ne'
    unfold cN
    rw [hBin x hx, VInf.PlainButBallot.y]
    simp only [hB, hD]
    by_cases h1 : Below (itree S) n m
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases h2 : m = n
      · rw [ite_eq_right fun h3 => h3.2 h2, ite_eq_left h2, h2]
        have e : ain (W.house c) x (a x) n = W.ℓ x * A x n := (mul_div_cancel₀ _ hx0).symm
        rw [e]; ring
      · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_right h2, hCe i (Or.inl rfl), hCe j (Or.inr rfl)]
        simp only [hav]; ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right fun h3 => h1 h3.1, ← VInf.PlainButBallot.y]
      show cN (W.house c) (W.r c z) (W.y c z) x (a x) m = _
      simp only [hC]; field_simp
  have ci := hCe i (Or.inl rfl) n
  have cj := hCe j (Or.inr rfl) n
  have ci0 := hC0 i (Or.inl rfl) n
  have cj0 := hC0 j (Or.inr rfl) n
  have rA := mul_le_mul_of_nonneg_left A1 (hr n)
  set d := (p j n - p i n) / 2 with hdd
  have hd0 : 0 < d := by rw [hdd]; linarith
  have Di : D i n = C i n - d := by simp only [hD, hav]; rw [ite_eq_left Below.refl, ite_eq_left trivial, ci, hdd]; ring
  have Dj : D j n = C j n + d := by simp only [hD, hav]; rw [ite_eq_left Below.refl, ite_eq_left trivial, cj, hdd]; ring
  have hDj0 : D j n ≤ D i n := by rw [Di, Dj, ci, cj, hdd]; linarith
  have hD0 : ∀ x, x = i ∨ x = j → ∀ m, 0 < D x m := fun x hx m => by
    by_cases h1 : Below (itree S) n m
    · by_cases h2 : m = n
      · rw [h2]
        have h3 : 0 < D j n := by rw [Dj]; linarith
        rcases hx with rfl | rfl
        · exact h3.trans_le hDj0
        · exact h3
      · simp only [hD]; rw [ite_eq_left h1, ite_eq_right h2]
        linarith [hC0 i (Or.inl rfl) m, hC0 j (Or.inr rfl) m]
    · simp only [hD]; rw [ite_eq_right h1]; exact hC0 x hx m
  -- together they gain at `n`, and lose nowhere
  set U : ℝ → ℝ := crraUtility σ with hU
  set η := U (D i n) + U (D j n) - U (C i n) - U (C j n) with hη
  have hη0 : 0 < η := by
    have h1 := closer_better hσ1 hd0 (x := D i n) (y := D j n) (by rw [Dj]; linarith) hDj0
    rw [show D i n + d = C i n by rw [Di]; ring, show D j n - d = C j n by rw [Dj]; ring] at h1
    rw [hη]; simp only [hU]; linarith
  have hπ : ∀ m, 0 < odds W i m := fun m => mul_pos (pow_pos (b.reg.β_pos i) _) (ho.pr_pos m)
  have node : ∀ m, (if m = n then odds W i n * η else 0) ≤ odds W i m * (U (D i m) + U (D j m) - U (C i m) - U (C j m)) := fun m => by
    by_cases h2 : m = n
    · rw [ite_eq_left h2, h2]
    · rw [ite_eq_right h2]
      refine mul_nonneg (hπ m).le ?_
      by_cases h1 : Below (itree S) n m
      · have h3 := mean_better hσ1 (hC0 i (Or.inl rfl) m) (hC0 j (Or.inr rfl) m)
        have e1 : ∀ x, D x m = (C i m + C j m) / 2 := fun x => by simp only [hD]; rw [ite_eq_left h1, ite_eq_right h2]
        rw [e1, e1]; simp only [hU]; linarith
      · have e1 : ∀ x, D x m = C x m := fun x => by simp only [hD]; rw [ite_eq_right h1]
        rw [e1, e1]; linarith
  -- values for each unit of work
  have hodds : ∀ x, x = i ∨ x = j → ∀ m, odds W x m = odds W i m := by
    rintro x (rfl | rfl) m
    · rfl
    · unfold odds; rw [hβ]
  have hsx : ∀ x, x = i ∨ x = j → W.σ x = σ := by rintro x (rfl | rfl) <;> [rfl; exact hσ.symm]
  set L : I → ℝ := fun x => W.ℓ x ^ (1 - σ) with hL
  have hL0 : ∀ x, x = i ∨ x = j → 0 < L x := fun x hx => Real.rpow_pos_of_pos (hne x hx) _
  have hval : ∀ x, x = i ∨ x = j → ∀ N, valN (W.at c z (W.y c z)) 0 x (B x) N - valN (W.at c z (W.y c z)) 0 x (a x) N
      = L x * dsum N fun m => odds W i m * (U (D x m) - U (C x m)) := fun x hx N => by
    unfold valN dsum
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_sub_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    set m : IHist S := ⟨t, v⟩
    show odds W x m * crraE (W.σ x) (cN (W.house c) (W.r c z) (W.y c z) x (B x) m)
      - odds W x m * crraE (W.σ x) (cN (W.house c) (W.r c z) (W.y c z) x (a x) m) = _
    have e : cN (W.house c) (W.r c z) (W.y c z) x (a x) m = W.ℓ x * C x m := (mul_div_cancel₀ _ (hne x hx).ne').symm
    rw [hcB x hx, e, crraE_eq (mul_pos (hne x hx) (hD0 x hx m)), crraE_eq (mul_pos (hne x hx) (hC0 x hx m)), hsx x hx,
      per_work hσ1 (hne x hx) (hD0 x hx m), per_work hσ1 (hne x hx) (hC0 x hx m), hodds x hx]
    simp only [hU, hL]; ring
  set ε := odds W i n * η / 4 with hε
  have hε0 : 0 < ε := by have := mul_pos (hπ n) hη0; positivity
  have bi := h.best i (B i) (hlim i (Or.inl rfl)) (fun m => by rw [hcB i (Or.inl rfl)]; exact mul_pos hi (hD0 i (Or.inl rfl) m)) (L i * ε) (mul_pos (hL0 i (Or.inl rfl)) hε0)
  have bj := h.best j (B j) (hlim j (Or.inr rfl)) (fun m => by rw [hcB j (Or.inr rfl)]; exact mul_pos hj (hD0 j (Or.inr rfl) m)) (L j * ε) (mul_pos (hL0 j (Or.inr rfl)) hε0)
  obtain ⟨N, h1, h2, h3⟩ := (bi.and (bj.and (eventually_gt_atTop n.1))).exists
  have v1 := hval i (Or.inl rfl) N
  have v2 := hval j (Or.inr rfl) N
  have g1 : dsum N (fun m => odds W i m * (U (D i m) - U (C i m))) ≤ ε := le_of_mul_le_mul_left (by linarith) (hL0 i (Or.inl rfl))
  have g2 : dsum N (fun m => odds W i m * (U (D j m) - U (C j m))) ≤ ε := le_of_mul_le_mul_left (by linarith) (hL0 j (Or.inr rfl))
  have g3 := dsum_mono' node N
  rw [dsum_at h3 _ fun m hm => ite_eq_right hm, ite_eq_left rfl] at g3
  have g4 : dsum N (fun m => odds W i m * (U (D i m) + U (D j m) - U (C i m) - U (C j m)))
      = dsum N (fun m => odds W i m * (U (D i m) - U (C i m))) + dsum N fun m => odds W i m * (U (D j m) - U (C j m)) := by
    unfold dsum
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [g4] at g3
  have := mul_pos (hπ n) hη0
  linarith

/-- **Whoever has more claims for each unit of work never has fewer (PROVED)**, through shocks, closures and the limit of no debt. -/
theorem order_kept [W.PlainButBallot] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {i j : I} (hi : 0 < W.ℓ i) (hj : 0 < W.ℓ j)
    (hβ : W.P.β i = W.P.β j) (hσ : W.σ i = W.σ j) (hr : ∀ n, 0 ≤ W.r c z n) (h0 : W.x0 j * W.ℓ i ≤ W.x0 i * W.ℓ j) (n : IHist S) :
    ain (W.house c) j (a j) n * W.ℓ i ≤ ain (W.house c) i (a i) n * W.ℓ j := by
  refine (itree S).induction (fun n => ain (W.house c) j (a j) n * W.ℓ i ≤ ain (W.house c) i (a i) n * W.ℓ j) (fun n hn => ?_) (fun n m hn ih => ?_) n
  · rw [CoreReads.ain_root hn, CoreReads.ain_root hn]
    have := mul_le_mul_of_nonneg_right h0 b.reg.K0_pos.le
    linarith
  · rw [CoreReads.ain_next hn, CoreReads.ain_next hn]
    exact step_order b ho h hi hj hβ hσ hr ih

/-- Near zero, whoever carries less than the limit allows may carry a little more out of a node, and more on as long as the limit binds. -/
theorem more_limits (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I} {n0 : IHist S} (h0 : ¬ Full W c a j n0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, Limits (W.house c) j fun n => a j n + ε * push W c a j n0 n := by
  have hain : ∀ (ε : ℝ) n, ain (W.house c) j (fun n => a j n + ε * push W c a j n0 n) n
      = ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n := fun ε n => by
    have := ain_diff (W := W) (c := c) j (fun n => a j n + ε * push W c a j n0 n) (a j) n
    have e : inn (fun m => a j m + ε * push W c a j n0 m - a j m) n = ε * inn (push W c a j n0) n := by
      unfold inn; rcases ipar n with _ | m
      · simp
      · ring
    linarith
  have hp : ∀ n, 0 ≤ push W c a j n0 n := fun n => by
    refine (itree S).induction (fun n => 0 ≤ push W c a j n0 n) (fun n hn => ?_) (fun n m hn ih => ?_) n
    all_goals
      by_cases e : n = n0
      · subst e; rw [push_self]; exact zero_le_one
      by_cases hF : Full W c a j n
      swap
      · rw [push_not e hF]
      rw [push_full e hF]
      unfold inn
    · rw [show ipar n = none from hn, mul_zero]
    · rw [show ipar n = some m from hn]; exact mul_nonneg (by linarith [b.δ_lt_one]) ih
  have key : ∀ n, ∀ᶠ ε : ℝ in 𝓝 0, W.kap n = 0 → a j n + ε * push W c a j n0 n
        ≤ (1 - W.P.δ) * (ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n) := fun n => by
    by_cases hF : Full W c a j n
    · refine Eventually.of_forall fun ε _ => ?_
      rw [push_full (by rintro rfl; exact h0 hF) hF, hF.2]
      have := hF.2
      exact le_of_eq (by ring)
    · by_cases hk : W.kap n = 0
      · have e1 : Continuous fun ε : ℝ => a j n + ε * push W c a j n0 n := by fun_prop
        have e2 : Continuous fun ε : ℝ => (1 - W.P.δ) * (ain (W.house c) j (a j) n + ε * inn (push W c a j n0) n) := by
          fun_prop
        have h4 : a j n < (1 - W.P.δ) * ain (W.house c) j (a j) n :=
          lt_of_le_of_ne ((h.limits j n).2 hk) fun e => hF ⟨hk, e⟩
        filter_upwards [(e1.tendsto 0).eventually_lt (e2.tendsto 0) (by simpa using h4)] with ε h6 _ using h6.le
      · exact Eventually.of_forall fun ε h0 => absurd h0 hk
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ range (n0.1 + k + 2), ∀ v : Fin t → S, W.kap ⟨t, v⟩ = 0 →
      a j ⟨t, v⟩ + ε * push W c a j n0 ⟨t, v⟩
        ≤ (1 - W.P.δ) * (ain (W.house c) j (a j) ⟨t, v⟩ + ε * inn (push W c a j n0) ⟨t, v⟩) := by
    rw [Filter.eventually_all_finset]
    exact fun t _ => eventually_all.2 fun v => key ⟨t, v⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with ε h2 h3 n
  rw [hain]
  refine ⟨add_nonneg (h.limits j n).1 (mul_nonneg (show 0 < ε from h2).le (hp n)), fun hk => ?_⟩
  by_cases hn : n.1 < n0.1 + k + 2
  · exact h3 n.1 (mem_range.2 hn) n.2 hk
  · obtain ⟨i1, i2⟩ := push_far (W := W) (c := c) (a := a) (j := j) ho (show n0.1 + k + 1 < n.1 by omega)
    dsimp only
    rw [i1, i2, mul_zero, add_zero, add_zero]
    exact (h.limits j n).2 hk

/-- **Whoever could carry more expects at most a unit from a claim (PROVED).** -/
theorem left_is_worth (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {j : I} {n : IHist S}
    (h0 : ¬ Full W c a j n) : meanOf W c z a j (claimPrice W c z a k j) n ≤ 1 := by
  have hw := wt_pos b ho h j n
  have hd := valE_deriv b ho h j n
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, slope (valE W c z a j n (n.1 + k + 2 + 1)) 0 ε ≤ 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (push_eats ho h j n), more_limits b ho h h0] with ε h2 h3 h4
    have h2 : 0 < ε := h2
    have h5 := push_no_gain ho h j n h4 h3
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h6 := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun x hx => (Set.mem_Ioi.1 hx).ne')
  have := nonpos_of_mul_nonpos_right (le_of_tendsto h6 hev) hw
  linarith

/-- **Whoever has strictly more claims for each unit of work keeps strictly more (PROVED)**, as long as it carries any. -/
theorem step_strict [W.PlainButBallot] (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) {i j : I} (hi : 0 < W.ℓ i) (hj : 0 < W.ℓ j)
    (hβ : W.P.β i = W.P.β j) (hσ : W.σ i = W.σ j) (hr : ∀ n, 0 < W.r c z n) {n : IHist S}
    (hin : ain (W.house c) j (a j) n * W.ℓ i < ain (W.house c) i (a i) n * W.ℓ j) (ha : 0 < a i n) : a j n * W.ℓ i < a i n * W.ℓ j := by
  have hr0 := fun n => (hr n).le
  refine lt_of_le_of_ne (step_order b ho h hi hj hβ hσ hr0 hin.le) fun e => ?_
  have hd : 0 < 1 - W.P.δ := by linarith [b.δ_lt_one]
  have hF : ¬ Full W c a i n := fun hF => by
    have h1 := mul_le_mul_of_nonneg_right ((h.limits j n).2 hF.1) hi.le
    have h2 := mul_lt_mul_of_pos_left hin hd
    rw [hF.2] at e
    have h3 : (1 - (W.house c).dep) = 1 - W.P.δ := rfl
    rw [h3] at h1
    linarith
  -- after `n` the two are the same for each unit of work
  have same : ∀ m, Below (itree S) n m → a j m * W.ℓ i = a i m * W.ℓ j ∧
      (m ≠ n → ain (W.house c) j (a j) m * W.ℓ i = ain (W.house c) i (a i) m * W.ℓ j) := fun m hm => by
    induction hm with
    | refl => exact ⟨e, fun h => absurd rfl h⟩
    | step _ hq ih =>
      rename_i m0 m1 _
      have h1 : ain (W.house c) j (a j) m1 * W.ℓ i = ain (W.house c) i (a i) m1 * W.ℓ j := by
        rw [CoreReads.ain_next hq, CoreReads.ain_next hq]; exact ih.1
      exact ⟨le_antisymm (step_order b ho h hi hj hβ hσ hr0 h1.le) (step_order b ho h hj hi hβ.symm hσ.symm hr0 h1.ge), fun _ => h1⟩
  set l := W.ℓ j / W.ℓ i with hl
  have hl0 : 0 < l := div_pos hj hi
  have eat : ∀ m, Below (itree S) n m → m ≠ n → eatN W c z a j m = l * eatN W c z a i m := fun m hm hne => by
    obtain ⟨h1, h2⟩ := same m hm
    have h2 := h2 hne
    rw [hl]
    unfold eatN cN
    rw [VInf.PlainButBallot.y, VInf.PlainButBallot.y]
    field_simp
    linear_combination W.r c z m * h2 - h1
  have full : ∀ m, Below (itree S) n m → m ≠ n → (Full W c a j m ↔ Full W c a i m) := fun m hm hne => by
    obtain ⟨h1, h2⟩ := same m hm
    have h2 := h2 hne
    unfold Full
    refine and_congr_right fun _ => ⟨fun h3 => ?_, fun h3 => ?_⟩
    · refine mul_right_cancel₀ hj.ne' ?_
      rw [← h1, h3, mul_assoc, h2, mul_assoc]
    · refine mul_right_cancel₀ hi.ne' ?_
      rw [h1, h3, mul_assoc, ← h2, mul_assoc]
  have next : ∀ m, Below (itree S) n m → ∀ s, Below (itree S) n (ich m s) ∧ ich m s ≠ n := fun m hm s =>
    ⟨.step hm (ipar_ich m s), fun e => CompleteLoopLongShareRisk.par_not_below (n := n) (i := m) (e ▸ ipar_ich m s) hm⟩
  have price : ∀ r m, Below (itree S) n m → m ≠ n → stepP W c z a j r m = stepP W c z a i r m := by
    intro r
    induction r with
    | zero => intro m _ _; rfl
    | succ r ih =>
      intro m hm hne
      by_cases h1 : Full W c a i m
      · rw [step_full h1, step_full ((full m hm hne).2 h1)]
        unfold meanOf paysAt
        rw [hβ, hσ]
        congr 1
        refine sum_congr rfl fun s _ => ?_
        obtain ⟨g1, g2⟩ := next m hm s
        rw [ih _ g1 g2, eat _ g1 g2, eat m hm hne, mul_div_mul_left _ _ hl0.ne']
      · rw [step_not h1, step_not fun h2 => h1 ((full m hm hne).1 h2)]
  have ep : ∀ m, 0 < eatN W c z a i m := h.pos i
  have hwi := wt_pos b ho h i n
  have ha' : 0 < a j n := pos_of_mul_pos_left (by rw [e]; exact mul_pos ha hj) hi.le
  have g1 := mul_le_mul_of_nonneg_left (left_is_worth (k := k) b ho h hF) hwi.le
  have g2 := mul_le_mul_of_nonneg_left (carried_is_worth (k := k) b ho h ha') (wt_pos b ho h j n).le
  rw [wt_mean ho h] at g1 g2
  have g3 : ∀ s, wt W c z a j (ich n s) * paysAt W c z (claimPrice W c z a k j) (ich n s)
      = l ^ (-W.σ i) * (wt W c z a i (ich n s) * paysAt W c z (claimPrice W c z a k i) (ich n s)) := fun s => by
    obtain ⟨g1, g2⟩ := next n .refl s
    unfold paysAt claimPrice wt
    rw [price _ _ g1 g2, eat _ g1 g2, ← hβ, ← hσ, Real.mul_rpow hl0.le (ep _).le]
    ring
  simp only [g3] at g2
  rw [← mul_sum] at g2
  have hL := Real.rpow_pos_of_pos hl0 (-W.σ i)
  have g4 := g2.trans (mul_le_mul_of_nonneg_left g1 hL.le)
  have g5 : eatN W c z a j n ^ (-W.σ i) ≤ (l * eatN W c z a i n) ^ (-W.σ i) := by
    rw [Real.mul_rpow hl0.le (ep _).le]
    unfold wt at g4
    rw [← hβ, ← hσ] at g4
    refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos (b.reg.β_pos i) n.1) (ho.pr_pos n))
    linarith
  -- and yet `i` eats more at `n`
  have g6 : eatN W c z a j n < l * eatN W c z a i n := by
    rw [hl, div_mul_eq_mul_div, lt_div_iff₀ hi]
    unfold eatN cN
    rw [VInf.PlainButBallot.y, VInf.PlainButBallot.y]
    have := mul_lt_mul_of_pos_left hin (hr n)
    linarith
  have hσ1 := b.σ_gt_one i
  exact absurd g5 (not_le.2 (Real.rpow_lt_rpow_of_neg (h.pos j n) g6 (by linarith)))

end Step

/-! ## Two classes who all work -/

/-- **Two classes.** Everybody works, and all have one patience and one curvature. Inside a class all hold the same number of claims for each unit of work at the start. `G` holds
more for each unit of work than the rest. -/
structure Classes {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] (D : VData I κ J) (G : Finset I) : Prop where
  works : ∀ j, 0 < D.ℓ j
  β : ∀ i j, D.P.β i = D.P.β j
  σ : ∀ i j, D.σ i = D.σ j
  inside : ∀ i j, (i ∈ G ↔ j ∈ G) → D.x0 i * D.ℓ j = D.x0 j * D.ℓ i
  apart : ∀ i ∈ G, ∀ j ∉ G, D.x0 j * D.ℓ i < D.x0 i * D.ℓ j
  some_in : G.Nonempty
  some_out : ∃ j, j ∉ G

section Both

variable {S : Type u} [Fintype S] [Nonempty S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} [W.PlainButBallot] {lbar c : ℝ} {k : ℕ} {z : Plan (IHist S)} {a : I → IHist S → ℝ} {G : Finset I}
  (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (h : W.VoteEq c z a) (hl : ∀ n, NodeLinks (W.full c) z a n) (hC : Classes W.toVData G)
include b ho h hl hC

/-- **Claims for each unit of work stay apart, at every node (PROVED).** -/
theorem classes_kept (n : IHist S) : (∀ i ∈ G, ∀ j, ain (W.house c) j (a j) n * W.ℓ i ≤ ain (W.house c) i (a i) n * W.ℓ j) ∧
    ∀ i ∈ G, ∀ j ∉ G, ain (W.house c) j (a j) n * W.ℓ i < ain (W.house c) i (a i) n * W.ℓ j := by
  have hr : ∀ n, 0 < W.r c z n := fun n => (by linarith [b.δ_lt_one] : (0 : ℝ) < 1 - W.P.δ).trans_le
    (CompleteLoopGroupExit.return_left b (hl n))
  have weak : ∀ n, ∀ i ∈ G, ∀ j, ain (W.house c) j (a j) n * W.ℓ i ≤ ain (W.house c) i (a i) n * W.ℓ j := fun n i hi j =>
    order_kept b ho h (hC.works i) (hC.works j) (hC.β i j) (hC.σ i j) (fun n => (hr n).le) (by
      by_cases hj : j ∈ G
      · exact (hC.inside j i ⟨fun _ => hi, fun _ => hj⟩).le
      · exact (hC.apart i hi j hj).le) n
  -- the top class always carries claims
  have top : ∀ n, ∀ i ∈ G, 0 < a i n := fun n i hi => by
    obtain ⟨s⟩ := id ‹Nonempty S›
    have h1 := (hl (ich n s)).owned.1
    rw [← CoreReads.ain_sum b h.clear] at h1
    have h2 : ∑ j, ain (W.house c) j (a j) (ich n s) * W.ℓ i ≤ ∑ j, ain (W.house c) i (a i) (ich n s) * W.ℓ j := sum_le_sum fun j _ => weak _ i hi j
    rw [← sum_mul, ← mul_sum, b.ℓ_sum, mul_one, CoreReads.ain_next (ipar_ich n s)] at h2
    exact (mul_pos h1 (hC.works i)).trans_le h2
  refine ⟨weak n, ?_⟩
  refine (itree S).induction (fun n => ∀ i ∈ G, ∀ j ∉ G, ain (W.house c) j (a j) n * W.ℓ i < ain (W.house c) i (a i) n * W.ℓ j) (fun n hn i hi j hj => ?_)
    (fun n m hn ih i hi j hj => ?_) n
  · rw [CoreReads.ain_root hn, CoreReads.ain_root hn]
    have := mul_lt_mul_of_pos_right (hC.apart i hi j hj) b.reg.K0_pos
    linarith
  · rw [CoreReads.ain_next hn, CoreReads.ain_next hn]
    exact step_strict b ho h (hC.works i) (hC.works j) (hC.β i j) (hC.σ i j) hr (ih i hi j hj) (top m i hi)

/-- **Who is above stays above (PROVED).** At every node everybody in `G` holds a larger part of all claims than of all work, and everybody else a smaller one. Real shocks, closures and the
limit of no debt. -/
theorem above_stays (n : IHist S) : (∀ i ∈ G, W.ℓ i < xN (W.full c) plain z a n i) ∧ ∀ j ∉ G, xN (W.full c) plain z a n j < W.ℓ j := by
  obtain ⟨h1, h2⟩ := classes_kept b ho h hl hC n
  have hK := (hl n).owned.1
  have hs := CoreReads.ain_sum (c := c) b h.clear n
  obtain ⟨g, hg⟩ := hC.some_in
  obtain ⟨o, hO⟩ := hC.some_out
  have e : ∀ j, xN (W.full c) plain z a n j = ain (W.house c) j (a j) n / kN (W.full c) plain z n := fun _ => rfl
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have h3 : ∑ j, ain (W.house c) j (a j) n * W.ℓ i < ∑ j, ain (W.house c) i (a i) n * W.ℓ j :=
      sum_lt_sum (fun j _ => h1 i hi j) ⟨o, mem_univ o, h2 i hi o hO⟩
    rw [← sum_mul, ← mul_sum, b.ℓ_sum, mul_one, hs] at h3
    rw [e, lt_div_iff₀ hK]; linarith
  · have h4 : ∀ i, ain (W.house c) j (a j) n * W.ℓ i ≤ ain (W.house c) i (a i) n * W.ℓ j := fun i => by
      by_cases hi : i ∈ G
      · exact (h2 i hi j hj).le
      · -- inside the lower class all hold the same for each unit of work
        have hr : ∀ n, 0 ≤ W.r c z n := fun n => (by linarith [b.δ_lt_one] : (0 : ℝ) ≤ 1 - W.P.δ).trans
          (CompleteLoopGroupExit.return_left b (hl n))
        exact order_kept b ho h (hC.works i) (hC.works j) (hC.β i j) (hC.σ i j) hr
          (hC.inside j i ⟨fun h => absurd h hj, fun h => absurd h hi⟩).le n
    have h3 : ∑ i, ain (W.house c) j (a j) n * W.ℓ i < ∑ i, ain (W.house c) i (a i) n * W.ℓ j :=
      sum_lt_sum (fun i _ => h4 i) ⟨g, mem_univ g, h2 g hg j hj⟩
    rw [← sum_mul, ← mul_sum, b.ℓ_sum, mul_one, hs] at h3
    rw [e, div_lt_iff₀ hK]; linarith

/-- **Votes by claims (PROVED).** The upper class does at least half of the work. Then its claims are more than half at every node, and every vote leaves the levy on work as far as the ballot allows. -/
theorem claims_vote [W.Plain] (hr : W.rule = VotingRulesOnMenu.majorityRule) (hw : 1 / 2 ≤ ∑ i ∈ G, W.ℓ i) (n : IHist S) :
    1 / 2 < ∑ i ∈ G, xN (W.full c) plain z a n i ∧ (0 < W.lam n → z n 2 = W.tlo) := by
  obtain ⟨h1, -⟩ := above_stays b ho h hl hC n
  have h2 : 1 / 2 < ∑ i ∈ G, xN (W.full c) plain z a n i := hw.trans_lt (sum_lt_sum_of_nonempty hC.some_in h1)
  refine ⟨h2, fun hn => ?_⟩
  by_contra hne
  have h3 := h.split_mem n
  rw [VInf.Plain.lo, VInf.Plain.hi] at h3
  have h4 : W.tlo < z n 2 := lt_of_le_of_ne h3.1 (Ne.symm hne)
  refine h.split_unbeaten n W.tlo (by rw [VInf.Plain.lo, VInf.Plain.hi]; exact ⟨le_rfl, h3.1.trans h3.2⟩) ⟨G, ?_, fun i hi =>
    CoreBrokenPromise.gain_split b ho h (hl n).owned.1 (hl n).room hn ?_⟩
  · rw [VInf.Plain.rl, hr]
    show 1 / 2 * ∑ j, xN (W.full c) plain z a n j < ∑ j ∈ G, xN (W.full c) plain z a n j
    have e : ∑ j, xN (W.full c) plain z a n j = 1 := by
      show ∑ j, ain (W.house c) j (a j) n / kN (W.full c) plain z n = 1
      rw [← sum_div, CoreReads.ain_sum b h.clear n, div_self (hl n).owned.1.ne']
    rw [e]; linarith
  · rw [VInf.Plain.lab]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith [h1 i hi])

/-- **Votes by heads (PROVED).** The lower class has more than half of the heads. Then every vote puts the levy on claims as far as the ballot allows. -/
theorem heads_vote [W.Plain] (hr : W.rule = headsRule I) (hm : 2 * G.card < Fintype.card I) (n : IHist S) (hn : 0 < W.lam n) : z n 2 = W.thi := by
  classical
  obtain ⟨-, h1⟩ := above_stays b ho h hl hC n
  by_contra hne
  have h3 := h.split_mem n
  rw [VInf.Plain.lo, VInf.Plain.hi] at h3
  have h4 : z n 2 < W.thi := lt_of_le_of_ne h3.2 hne
  refine h.split_unbeaten n W.thi (by rw [VInf.Plain.lo, VInf.Plain.hi]; exact ⟨h3.1.trans h3.2, le_rfl⟩) ⟨univ \ G, ?_, fun j hj =>
    CoreBrokenPromise.gain_split b ho h (hl n).owned.1 (hl n).room hn ?_⟩
  · rw [VInf.Plain.rl, hr]
    show 1 / 2 * ∑ _j : I, (1 : ℝ) < ∑ _j ∈ univ \ G, (1 : ℝ)
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, card_univ, card_sdiff_of_subset (subset_univ G), card_univ,
      Nat.cast_sub (card_le_univ G)]
    have : 2 * (G.card : ℝ) < Fintype.card I := by exact_mod_cast hm
    linarith
  · rw [VInf.Plain.lab]
    exact mul_pos (by linarith) (by linarith [h1 j (mem_sdiff.1 hj).2])

end Both

/-! ## One town, two charters, and everybody works -/

section Charters

variable {S : Type u} [Fintype S] [Nonempty S] [DecidableEq S] {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {W : VInf S I κ J} {lbar : ℝ} {k : ℕ} {G : Finset I}

/-- An outcome that keeps the accounts. -/
def Kept (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ) : Prop := W.VoteEq c z a ∧ ∀ n, NodeLinks (W.full c) z a n

omit [Nonempty S] [DecidableEq S] in
theorem under (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) {r : VotingRulesOnMenu.VotingRule I} (hq : 1 / 2 ≤ r.quota)
    (hc : ∀ j, Continuous fun x => r.weights x j) : VoteBase (charter W r).toVData lbar ∧ InfOK (charter W r) lbar k :=
  ⟨{ b with quota := hq, weights_cont := hc }, ⟨ho.lam_nonneg, ho.lam_le, ho.open_or, ho.rows, ho.pr_pos, ho.pr_root, ho.pr_sum⟩⟩

/-- There is an outcome, from the core's existence theorem. -/
theorem kept_exists (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hC : Classes W.toVData G) : ∃ c z a, Kept W c z a := by
  have : Nonempty I := ⟨hC.some_in.choose⟩
  obtain ⟨m0, M, c, ch, z, a, h1, h2, hv, h3, h4, hfull, hzB⟩ := vote_equilibrium_no_last_date b ho fun j => Or.inl (hC.works j)
  exact ⟨c, z, a, hv, fun n => (CompleteLoopWitness.links_of_vote b ho.lam_nonneg ho.lam_le hv h1 h2 h3 (fun n => (h4 n).1) hfull hzB n).1⟩

/-- **The first charter decides every vote on the levy, when everybody works and saves (PROVED).** Take two classes with one patience and one curvature. The upper class starts with more claims for
each unit of work. It does at least half of the work and is less than half of the heads. Give the same people, technology, shocks and first claims one of two charters.

1. Votes by claims. There is an outcome. In every outcome the upper class holds more than half of all claims at every node, and every vote leaves the levy on work as far as the
   ballot allows.
2. Votes by heads. There is an outcome. In every outcome every vote puts the levy on claims as far as the ballot allows.

In both, everybody in the upper class holds more than its part of the work at every node, and everybody else less. -/
theorem first_charter_working (b : VoteBase W.toVData lbar) (ho : InfOK W lbar k) (hC : Classes W.toVData G) (hw : 1 / 2 ≤ ∑ i ∈ G, W.ℓ i)
    (hm : 2 * G.card < Fintype.card I) :
    ((∃ c z a, Kept (charter W VotingRulesOnMenu.majorityRule) c z a) ∧ ∀ c z a, Kept (charter W VotingRulesOnMenu.majorityRule) c z a → ∀ n,
      (0 < W.lam n → z n 2 = W.tlo) ∧ 1 / 2 < ∑ i ∈ G, xN ((charter W VotingRulesOnMenu.majorityRule).full c) plain z a n i ∧
        (∀ i ∈ G, W.ℓ i < xN ((charter W VotingRulesOnMenu.majorityRule).full c) plain z a n i) ∧
        ∀ j ∉ G, xN ((charter W VotingRulesOnMenu.majorityRule).full c) plain z a n j < W.ℓ j) ∧
    ((∃ c z a, Kept (charter W (headsRule I)) c z a) ∧ ∀ c z a, Kept (charter W (headsRule I)) c z a → ∀ n,
      (0 < W.lam n → z n 2 = W.thi) ∧
        (∀ i ∈ G, W.ℓ i < xN ((charter W (headsRule I)).full c) plain z a n i) ∧ ∀ j ∉ G, xN ((charter W (headsRule I)).full c) plain z a n j < W.ℓ j) := by
  obtain ⟨b1, o1⟩ := under b ho (r := VotingRulesOnMenu.majorityRule) le_rfl fun j => continuous_apply j
  obtain ⟨b2, o2⟩ := under b ho (r := headsRule I) le_rfl fun _ => continuous_const
  have C1 : Classes (charter W VotingRulesOnMenu.majorityRule).toVData G := ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
  have C2 : Classes (charter W (headsRule I)).toVData G := ⟨hC.works, hC.β, hC.σ, hC.inside, hC.apart, hC.some_in, hC.some_out⟩
  refine ⟨⟨kept_exists b1 o1 C1, fun c z a h n => ?_⟩, ⟨kept_exists b2 o2 C2, fun c z a h n => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := claims_vote b1 o1 h.1 h.2 C1 rfl hw n
    exact ⟨h2, h1, above_stays b1 o1 h.1 h.2 C1 n⟩
  · exact ⟨fun hn => heads_vote b2 o2 h.1 h.2 C2 rfl hm n hn, above_stays b2 o2 h.1 h.2 C2 n⟩

end Charters

/-! ## Yearly numbers -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopCapitalRange CompleteLoopRepairInfinite CompleteLoopVoteTreeJoin CompleteLoopRepairTree
  CompleteLoopVoteTight CompleteLoopRepairLedger InstitutionalAccessControl CompleteLoopRepairRisk CompleteLoopVoteMarket CompleteLoopOneOutcome

/-- Three households who all work, with patience `0.94` and curvature `3/2`. The first does 60% of the work and starts with 90% of all claims. The other two do 20% of the work each and start with 5% each. The
whole split of the levy is on the ballot. -/
noncomputable def allD : VData (Fin 3) (Fin 1) (Fin 1) :=
  { threeD (fun _ => true) 1 1 (1 / 4) (1 / 2) with x0 := ![9 / 10, 1 / 20, 1 / 20], ℓ := ![3 / 5, 1 / 5, 1 / 5] }

/-- The three with the canonical institution's tight levy, and real shocks after which a failed repair shuts financing. -/
noncomputable def allW : VInf Bool (Fin 3) (Fin 1) (Fin 1) :=
  onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP allD (1 / 10000)

theorem allD_base : VoteBase allD (1 / 50) where
  reg := threeP_regular (by norm_num) (by norm_num)
  mreg := fixedL_reg (threeP_regular (by norm_num) (by norm_num)) (by norm_num [threeP, scarceP, ordP])
  top := fixedL_top (threeP_regular (by norm_num) (by norm_num)) (by norm_num [threeP, scarceP, ordP])
  β_lt_one := fun _ => by show (47 / 50 : ℝ) < 1; norm_num
  σ_gt_one := fun _ => by show (1 : ℝ) < 3 / 2; norm_num
  ℓ_nonneg := fun j => by show 0 ≤ (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
  ℓ_sum := by show ∑ j, (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) j = 1; norm_num [Fin.sum_univ_three]
  δ_pos := by norm_num [allD, threeD, threeP, scarceP, ordP]
  δ_lt_one := by norm_num [allD, threeD, threeP, scarceP, ordP]
  lbar_nonneg := by norm_num
  tlo_nonneg := le_rfl
  tlo_le := zero_le_one
  thi_le_one := le_rfl
  cap_ok := by norm_num [allD, threeD, fixedL, threeP, scarceP, ordP]
  wage_ok := by norm_num [allD, threeD, fixedL, threeP, scarceP, ordP]
  x0_nonneg := fun j => by show 0 ≤ (![9 / 10, 1 / 20, 1 / 20] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
  x0_sum := by show ∑ j, (![9 / 10, 1 / 20, 1 / 20] : Fin 3 → ℝ) j = 1; norm_num [Fin.sum_univ_three]
  able := fun j => Or.inl (by show 0 < (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) j; fin_cases j <;> norm_num)
  work_nonneg := fun _ _ _ _ _ => le_rfl
  work_sum := fun C K _ _ => by
    show ∑ _j : Fin 3, (0 : ℝ) = (1 - scarceP.α - scarceP.γ - (1 - scarceP.α - scarceP.γ)) * _
    simp
  dc_nonneg := le_rfl
  dc_lt_one := one_pos
  bc_pos := by show (0 : ℝ) < 100; norm_num
  quota := le_rfl
  weights_cont := fun j => continuous_apply j

theorem allD_classes : Classes allD {0} where
  works := fun j => by show 0 < (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) j; fin_cases j <;> norm_num
  β := fun _ _ => rfl
  σ := fun _ _ => rfl
  inside := fun i j h => by
    show (![9 / 10, 1 / 20, 1 / 20] : Fin 3 → ℝ) i * (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) j
      = (![9 / 10, 1 / 20, 1 / 20] : Fin 3 → ℝ) j * (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) i
    fin_cases i <;> fin_cases j <;> first | rfl | (exact absurd h (by decide))
  apart := fun i hi j hj => by
    rw [mem_singleton] at hi hj
    subst hi
    show (![9 / 10, 1 / 20, 1 / 20] : Fin 3 → ℝ) j * (3 / 5) < 9 / 10 * (![3 / 5, 1 / 5, 1 / 5] : Fin 3 → ℝ) j
    fin_cases j
    · exact absurd rfl hj
    · norm_num
    · norm_num
  some_in := singleton_nonempty 0
  some_out := ⟨1, by decide⟩

/-- **Witness (PROVED, non-vacuity).** All numbers are yearly, patience included. Under votes by claims the levy is on work at every node and the first household keeps more than 60% of all claims. Under votes by
heads the levy is on claims at every node. Both charters have an outcome. -/
theorem all_work_witness :
    ((∃ c z a, Kept (charter allW VotingRulesOnMenu.majorityRule) c z a) ∧ ∀ c z a, Kept (charter allW VotingRulesOnMenu.majorityRule) c z a → ∀ n,
      z n 2 = 0 ∧ 3 / 5 < xN ((charter allW VotingRulesOnMenu.majorityRule).full c) plain z a n 0) ∧
    ((∃ c z a, Kept (charter allW (headsRule (Fin 3))) c z a) ∧ ∀ c z a, Kept (charter allW (headsRule (Fin 3))) c z a → ∀ n,
      z n 2 = 1 ∧ 3 / 5 < xN ((charter allW (headsRule (Fin 3))).full c) plain z a n 0) := by
  have ho0 := (twinRisk_ok one_pos).2
  have ho : InfOK allW (1 / 50) 1 := ⟨ho0.lam_nonneg, ho0.lam_le, ho0.open_or, ho0.rows, ho0.pr_pos, ho0.pr_root, ho0.pr_sum⟩
  have hlam : ∀ n, 0 < allW.lam n := three_lam (fun _ => true) 1 1 (1 / 4) (1 / 2)
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := first_charter_working (W := allW) (G := {0}) allD_base ho allD_classes
    (by rw [sum_singleton]; show (1 / 2 : ℝ) ≤ 3 / 5; norm_num) (by decide)
  exact ⟨⟨h1, fun c z a h n => ⟨(h2 c z a h n).1 (hlam n), (h2 c z a h n).2.2.1 0 (mem_singleton_self 0)⟩⟩,
    ⟨h3, fun c z a h n => ⟨(h4 c z a h n).1 (hlam n), (h4 c z a h n).2.1 0 (mem_singleton_self 0)⟩⟩⟩

end Witness

end CoreAboveStays

#print axioms CoreAboveStays.closer_better
#print axioms CoreAboveStays.mean_better
#print axioms CoreAboveStays.per_work
#print axioms CoreAboveStays.step_order
#print axioms CoreAboveStays.order_kept
#print axioms CoreAboveStays.more_limits
#print axioms CoreAboveStays.left_is_worth
#print axioms CoreAboveStays.step_strict
#print axioms CoreAboveStays.classes_kept
#print axioms CoreAboveStays.above_stays
#print axioms CoreAboveStays.claims_vote
#print axioms CoreAboveStays.heads_vote
#print axioms CoreAboveStays.under
#print axioms CoreAboveStays.kept_exists
#print axioms CoreAboveStays.first_charter_working
#print axioms CoreAboveStays.allD_base
#print axioms CoreAboveStays.allD_classes
#print axioms CoreAboveStays.all_work_witness
