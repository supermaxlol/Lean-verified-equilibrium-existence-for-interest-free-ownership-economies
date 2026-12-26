/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreClaimsTree

/-!
# A market for claims: prices stay in a band, and every finite tree has an equilibrium

Status: PROVED on finite trees.

`CoreClaimsTree` finds an equilibrium when capital and the worth of claims are read in a band. Here the band is found from technology and people alone, and no equilibrium
leaves it.

* `eats_fl`: a household that comes into a node with one part in `N` of all claims, or more, never eats near nothing. With work it can live on its pay. Without work it can
  always not trade. The bound counts from the node that is entered, not from the node where it bought. It holds at a last date too.
* `claims_range`: the band is never left. Too little capital, or claims worth too little, would make everybody want to save more than there is. At a node with financing shut,
  claims worth too much would bring so little that whoever holds many would sell. It goes back from the next open node, `k` steps at most.
* `claims_on_every_tree`: an equilibrium on every finite tree, with one band for all of them.
* `price_rule`: capital is never eaten. With financing open a claim costs at most one, and less than one only where nothing is built.
* `goods_balance`: every use of output, named.

At a last date claims are worth nothing (`last_zero`), while the reading there gives at least `v0`. No return uses that reading, since nothing comes after.

## Limits
- The tree is finite. `CoreClaimsForever` has no last date.
- Votes on the split and on compute take the prices of claims as given.
- The band is proved to exist and is not computed. Uniqueness is not claimed.
- Curvature `σ` is above one for every household.
- A household without work has to meet `β (1-δ)^(1-σ) < 1`, that is `β < (1-δ)^(σ-1)`. It rules out very patient owners when wear or curvature is high. The core asks the
  same with no last date. The proof uses it to bound what an owner eats. It is not shown to be needed here.
- After a last date the capital that wear leaves is worth nothing and stays unused. `goods_balance` is about output, not about that capital.
- The band can be very wide. Its top grows by a factor with each closure in a row. So prices are bounded, and nothing says that they stay near one.
- Nothing here says that a price is at most what later payments are worth to one holder.
-/

namespace CoreClaimsBand

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopTree
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopTreeEconomy CompleteLoopTreeRange CompleteLoopVoteTreeRange CompleteLoopNodeRange CompleteLoopRationed
  CrraGeneralSigma CoreClaimsTree


/-! ## Households that can always save, and may always eat -/

section House

variable {Nd I : Type*} [DecidableEq Nd] [Fintype Nd] {T : TreeEcon Nd I} {r : Nd → ℝ}
  {y : I → Nd → ℝ} {j : I} {a : Nd → ℝ} {σ : ℝ}

/-- **Whoever holds something can hold less (PROVED).** So its marginal utility is at most what the claims bring. -/
theorem euler_spend (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hπ : ∀ n, 0 < T.π j n) (hκ : ∀ n, T.κ n = 1)
    (h : BestN T σ r y j a) {n : Nd} (hn : 0 < a n) :
    T.π j n * cN T r y j a n ^ (-σ)
      ≤ ∑ k ∈ univ.filter (fun k => T.tr.par k = some n), T.π j k * (cN T r y j a k ^ (-σ) * r k) := by
  have hb : Limits T j (bump a n (-a n)) := fun k => by
    refine ⟨?_, fun hk => absurd ((hκ k).symm.trans hk) one_ne_zero⟩
    by_cases hk : k = n
    · subst hk; simp [bump]
    · simpa [bump, hk] using (h.1 k).1
  have h1 := first_order hσ hσ1 hπ h hb
  have h2 : ∀ k, T.π j k * (cN T r y j a k ^ (-σ) * dir T r j a (bump a n (-a n)) k)
      = ((if T.tr.par k = some n then T.π j k * (cN T r y j a k ^ (-σ) * r k) else 0)
        - if k = n then T.π j n * cN T r y j a n ^ (-σ) else 0) * (-a n) := fun k => by
    unfold dir
    rw [ain_bump]
    by_cases hk : k = n
    · subst hk
      rw [ite_eq_right (par_ne k), ite_eq_right (par_ne k), ite_eq_left rfl]
      simp only [bump, ite_true]; ring
    · rw [ite_eq_right hk]
      simp only [bump, hk, ite_false]
      split_ifs <;> ring
  rw [sum_congr rfl fun k _ => h2 k, ← sum_mul, sum_sub_distrib, sum_ite_eq' univ n,
    ← sum_filter] at h1
  simp only [mem_univ, ite_true] at h1
  by_contra hne
  push Not at hne
  linarith [mul_pos (sub_pos.mpr hne) hn]

/-- A power bound turned round. -/
theorem le_of_rpow_neg {σ c W R : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hW : 0 < W) (hR : 0 < R)
    (h : R * W ^ (-σ) ≤ c ^ (-σ)) : c ≤ W / R ^ (1 / σ) := by
  have h1 : 0 < W / R ^ (1 / σ) := div_pos hW (Real.rpow_pos_of_pos hR _)
  have h2 : (W / R ^ (1 / σ)) ^ (-σ) = R * W ^ (-σ) := by
    rw [Real.div_rpow hW.le (Real.rpow_pos_of_pos hR _).le, ← Real.rpow_mul hR.le,
      show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
  rw [← h2] at h
  exact (Real.rpow_le_rpow_iff_of_neg h1 hc (neg_neg_of_pos hσ)).mp h

/-- **What a household eats from node `n` on (PROVED).** Take any plan `pl` that it can follow from node `n` on, with what it
brings into `n`. Let the plan eat at least `low`, and let the discounted chances weighted by `low ^ (1 - σ)` shrink by a part `ρ` at each date. Then the
best plan eats at least `low n * (1 - ρ) ^ (1 / (σ - 1))` at `n`. The bound counts from the node that is entered. It doesn't see how long the tree is. -/
theorem branch_floor (hσ : 1 < σ) (hπ : ∀ n, 0 < T.π j n) (hκ : ∀ n, T.κ n = 1)
    (h : BestN T σ r y j a) {n : Nd} {pl low : Nd → ℝ} {ρ : ℝ} (hρ : ρ < 1)
    (hpl : ∀ k, 0 ≤ pl k) (hl : ∀ k, Below T.tr n k → 0 < low k)
    (hle : ∀ k, Below T.tr n k → low k ≤ r k * (if k = n then ain T j a n else ain T j pl k) + y j k - pl k)
    (hkid : ∀ k, Below T.tr n k → ∑ c ∈ univ.filter (fun c => T.tr.par c = some k), T.π j c * low c ^ (1 - σ)
      ≤ ρ * (T.π j k * low k ^ (1 - σ))) :
    low n * (1 - ρ) ^ (1 / (σ - 1)) ≤ cN T r y j a n := by
  classical
  have hs : 0 < σ - 1 := by linarith
  have hrk : ∀ k, Below T.tr n k → T.tr.rank n ≤ T.tr.rank k := fun k hk => by
    induction hk with
    | refl => exact le_rfl
    | step _ hp ih => rw [T.tr.rank_par _ _ hp]; omega
  set b : Nd → ℝ := fun k => if Below T.tr n k then pl k else a k with hb
  have hbin : ∀ k, Below T.tr n k → ain T j b k = if k = n then ain T j a n else ain T j pl k := fun k hk => by
    cases hk with
    | refl =>
      rw [ite_eq_left rfl]
      unfold ain
      rcases hp : T.tr.par n with _ | m
      · rfl
      · have : ¬ Below T.tr n m := fun hm => by
          have := hrk m hm; have := T.tr.rank_par _ _ hp; omega
        simp only [hb, this, ite_false]
    | step hm hp =>
      rename_i m
      have hkn : k ≠ n := by
        rintro rfl; have := hrk m hm; have := T.tr.rank_par _ _ hp; omega
      rw [ite_eq_right hkn]
      unfold ain
      rw [hp]
      simp only [hb, hm, ite_true]
  have hboff : ∀ k, ¬ Below T.tr n k → cN T r y j b k = cN T r y j a k := fun k hk => by
    unfold cN ain
    have h1 : b k = a k := by simp only [hb, hk, ite_false]
    rw [h1]
    rcases hp : T.tr.par k with _ | m
    · rfl
    · have : ¬ Below T.tr n m := fun hm => hk (hm.step hp)
      simp only [hb, this, ite_false]
  have hbon : ∀ k, Below T.tr n k → low k ≤ cN T r y j b k := fun k hk => by
    have h1 : b k = pl k := by simp only [hb, hk, ite_true]
    unfold cN
    rw [hbin k hk, h1]
    exact hle k hk
  have hlim : Limits T j b := fun k => ⟨by
    by_cases hk : Below T.tr n k
    · simp only [hb, hk, ite_true]; exact hpl k
    · simp only [hb, hk, ite_false]; exact (h.1 k).1, fun hk => absurd ((hκ k).symm.trans hk) one_ne_zero⟩
  have hbc : ∀ k, 0 < cN T r y j b k := fun k => by
    by_cases hk : Below T.tr n k
    · exact (hl k hk).trans_le (hbon k hk)
    · rw [hboff k hk]; exact h.2.1 k
  have hbest := h.2.2 b hlim hbc
  have hu : ∀ c, crraUtility σ c = 1 / (σ - 1) - c ^ (1 - σ) / (σ - 1) := fun c => by
    unfold crraUtility
    rw [← neg_div_neg_eq, neg_sub, neg_sub, ← sub_div]
  have h2 : ∑ k, T.π j k * cN T r y j a k ^ (1 - σ) ≤ ∑ k, T.π j k * cN T r y j b k ^ (1 - σ) := by
    unfold uN at hbest
    simp only [hu, mul_sub, sum_sub_distrib, mul_div_assoc', ← sum_div] at hbest
    exact (div_le_div_iff_of_pos_right hs).mp (by linarith)
  set B : Finset Nd := univ.filter fun k => Below T.tr n k with hB
  have hmB : ∀ k, k ∈ B ↔ Below T.tr n k := fun k => by simp [hB]
  have h3 : ∑ k ∈ B, T.π j k * cN T r y j a k ^ (1 - σ) ≤ ∑ k ∈ B, T.π j k * cN T r y j b k ^ (1 - σ) := by
    have e1 := sum_filter_add_sum_filter_not univ (fun k => Below T.tr n k) fun k => T.π j k * cN T r y j a k ^ (1 - σ)
    have e2 := sum_filter_add_sum_filter_not univ (fun k => Below T.tr n k) fun k => T.π j k * cN T r y j b k ^ (1 - σ)
    have e3 : ∑ k ∈ univ.filter (fun k => ¬ Below T.tr n k), T.π j k * cN T r y j b k ^ (1 - σ)
        = ∑ k ∈ univ.filter (fun k => ¬ Below T.tr n k), T.π j k * cN T r y j a k ^ (1 - σ) :=
      sum_congr rfl fun k hk => by rw [hboff k (mem_filter.mp hk).2]
    linarith
  -- the weights add up
  set g : Nd → ℝ := fun k => T.π j k * low k ^ (1 - σ) with hg
  have hg0 : ∀ k ∈ B, 0 < g k := fun k hk =>
    mul_pos (hπ k) (Real.rpow_pos_of_pos (hl k ((hmB k).mp hk)) _)
  have hnB : n ∈ B := (hmB n).mpr .refl
  have h4 : ∑ k ∈ B, g k ≤ g n + ρ * ∑ k ∈ B, g k := by
    have e1 : ∑ k ∈ B.erase n, g k = ∑ k ∈ B, ∑ c ∈ univ.filter (fun c => T.tr.par c = some k), g c := by
      rw [← sum_biUnion]
      · refine sum_congr ?_ fun _ _ => rfl
        ext c
        simp only [mem_erase, mem_biUnion, mem_filter, mem_univ, true_and, hmB]
        constructor
        · rintro ⟨hc, hk⟩
          cases hk with
          | refl => exact absurd rfl hc
          | step hm hp => exact ⟨_, hm, hp⟩
        · rintro ⟨m, hm, hp⟩
          refine ⟨?_, hm.step hp⟩
          rintro rfl; have := hrk m hm; have := T.tr.rank_par _ _ hp; omega
      · intro k _ k' _ hkk
        refine disjoint_left.mpr fun c hc hc' => hkk ?_
        have h1 := (mem_filter.mp hc).2
        have h2 := (mem_filter.mp hc').2
        exact Option.some.inj (h1.symm.trans h2)
    rw [← add_sum_erase _ _ hnB, e1, mul_add, mul_sum]
    have h5 := sum_le_sum fun k (hk : k ∈ B) => hkid k ((hmB k).mp hk)
    have h6 : ∑ k ∈ B, ρ * g k = ρ * g n + ∑ k ∈ B.erase n, ρ * g k := (add_sum_erase _ _ hnB).symm
    have h7 : ρ * ∑ k ∈ B, ∑ c ∈ univ.filter (fun c => T.tr.par c = some k), g c = ∑ k ∈ B.erase n, ρ * g k := by
      rw [← e1, mul_sum]
    rw [← mul_sum, h7]
    linarith
  have h5 : ∑ k ∈ B, T.π j k * cN T r y j b k ^ (1 - σ) ≤ ∑ k ∈ B, g k := sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hl k ((hmB k).mp hk)) (hbon k ((hmB k).mp hk))
      (by linarith)) (hπ k).le
  have h6 : T.π j n * cN T r y j a n ^ (1 - σ) ≤ ∑ k ∈ B, T.π j k * cN T r y j a k ^ (1 - σ) :=
    single_le_sum (f := fun k => T.π j k * cN T r y j a k ^ (1 - σ))
      (fun k _ => mul_nonneg (hπ k).le (Real.rpow_pos_of_pos (h.2.1 k) _).le) hnB
  have hρ' : 0 < 1 - ρ := by linarith
  have h7 : (1 - ρ) * cN T r y j a n ^ (1 - σ) ≤ low n ^ (1 - σ) := by
    refine le_of_mul_le_mul_left ?_ (hπ n)
    have := mul_le_mul_of_nonneg_left (h6.trans (h3.trans h5)) hρ'.le
    have e : g n = T.π j n * low n ^ (1 - σ) := rfl
    linarith
  have hln := hl n .refl
  have e : (low n * (1 - ρ) ^ (1 / (σ - 1))) ^ (1 - σ) = low n ^ (1 - σ) / (1 - ρ) := by
    rw [Real.mul_rpow hln.le (Real.rpow_pos_of_pos hρ' _).le, ← Real.rpow_mul hρ'.le,
      show 1 / (σ - 1) * (1 - σ) = -1 by field_simp; ring, Real.rpow_neg_one, div_eq_mul_inv]
  refine (Real.rpow_le_rpow_iff_of_neg (h.2.1 n) (mul_pos hln (Real.rpow_pos_of_pos hρ' _))
    (show 1 - σ < 0 by linarith)).mp ?_
  rw [e, le_div_iff₀ hρ']
  linarith

end House

/-! ## The numbers of the band -/

section Numbers

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- The least part of output that is left to capital. -/
def aLow (D : VData I κ J) (lbar : ℝ) : ℝ := (1 - D.topUp) * (D.prod.α - D.thi * lbar)
/-- The least part of output that is left to labour. -/
def wLow (D : VData I κ J) (lbar : ℝ) : ℝ := D.prod.ω - (1 - D.tlo) * lbar

/-- **The numbers of the band.** They depend on technology, on people, on the levy's bound and on the bound `k` for closures in a row. No tree is
named. `m (1-δ)^k` is the least capital and `M` the most, `y1` the least output, `fl` the least that a large holder eats, `v0` the least that all claims are worth, and `G i`
the most they are worth at a node with financing shut, with `i` more closures to come at most. -/
structure Edges (D : VData I κ J) (lbar lq q : ℝ) (k : ℕ) (m M y1 fl v0 : ℝ) (G : ℕ → ℝ) : Prop where
  m_pos : 0 < m
  m_le : m ≤ D.P.K0
  K0_le : D.P.K0 ≤ M
  top_M : D.prod.top M + (1 - D.P.δ) * M ≤ M
  y1_pos : 0 < y1
  y1_le : y1 ≤ (q * (1 - D.P.δ) ^ k) ^ D.prod.g * D.prod.top (m * (1 - D.P.δ) ^ k)
  m_step : ∑ j, 2 * D.prod.top m / (D.P.β j * (aLow D lbar * ((q * (1 - D.P.δ) ^ k) ^ D.prod.g * D.prod.top m / m))) ^ (1 / D.σ j) + m
    < (aLow D lbar + wLow D lbar) * y1
  fl_pos : 0 < fl
  fl_work : ∀ j, 0 < D.ℓ j → fl ≤ lq * D.ℓ j * (wLow D lbar * y1) * (1 - D.P.β j) ^ (1 / (D.σ j - 1))
  fl_hold : ∀ j, D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1 →
    fl ≤ m * (1 - D.P.δ) ^ k / Fintype.card I * (aLow D lbar * y1 / M)
      * (1 - D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j)) ^ (1 / (D.σ j - 1))
  G_ge : ∀ i, M ≤ G i
  G_mono : Monotone G
  G_step : ∀ i j, D.P.β j * (D.prod.top M + G i) * fl ^ (-D.σ j) < G (i + 1) * D.prod.top M ^ (-D.σ j)
  v0_pos : 0 < v0
  v0_top : v0 ≤ D.prod.top m
  v0_m : v0 ≤ M
  v0_step : ∑ j, 2 * D.prod.top M / (D.P.β j * (aLow D lbar * y1 / v0)) ^ (1 / D.σ j) + v0
    < (aLow D lbar + wLow D lbar) * y1

theorem aLow_pos {D : VData I κ J} {lbar : ℝ} (b : Base D lbar) : 0 < aLow D lbar := by
  unfold aLow; linarith [b.cap_ok]

theorem wLow_pos {D : VData I κ J} {lbar : ℝ} (b : Base D lbar) : 0 < wLow D lbar := by
  unfold wLow; linarith [b.wage_ok]

omit [DecidableEq I] in
/-- What is wanted falls to nothing as the return grows. -/
theorem wanted_zero {β σ : I → ℝ} (hβ : ∀ j, 0 < β j) (hσ : ∀ j, 0 < σ j) (C : ℝ) :
    Tendsto (fun R : ℝ => ∑ j, C / (β j * R) ^ (1 / σ j)) atTop (𝓝 0) := by
  have h : ∀ j, Tendsto (fun R : ℝ => C / (β j * R) ^ (1 / σ j)) atTop (𝓝 0) := fun j =>
    Tendsto.div_atTop tendsto_const_nhds ((tendsto_rpow_atTop (one_div_pos.mpr (hσ j))).comp
      (tendsto_id.const_mul_atTop (hβ j)))
  simpa using tendsto_finsetSum univ fun j _ => h j

/-- **The numbers exist (PROVED).** -/
theorem edges_exist [Nonempty I] {D : VData I κ J} {lbar lq q : ℝ} (b : Base D lbar) (hlq : 0 < lq) (hq : 0 < q) (k : ℕ) :
    ∃ m M y1 fl v0 G, Edges D lbar lq q k m M y1 fl v0 G := by
  have ha := aLow_pos b
  have hw := wLow_pos b
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hd1 : 1 - D.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hs := pow_pos hd k
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have hσ : ∀ j, 0 < D.σ j := fun j => one_pos.trans (b.σ_gt_one j)
  have hβ := b.reg.β_pos
  have hK0 := b.reg.K0_pos
  set η := (q * (1 - D.P.δ) ^ k) ^ D.prod.g with hη
  have hη0 : 0 < η := Real.rpow_pos_of_pos (mul_pos hq hs) _
  -- the top
  obtain ⟨M, hM1, hM2⟩ : ∃ M, D.prod.top M / M < D.P.δ ∧ D.P.K0 ≤ M :=
    ((b.top.inf.eventually_lt_const b.δ_pos).and (eventually_ge_atTop _)).exists
  have hM : 0 < M := hK0.trans_le hM2
  have hTM : 0 < D.prod.top M := top_pos' b.mreg hM
  rw [div_lt_iff₀ hM] at hM1
  -- the least capital
  set W := (aLow D lbar + wLow D lbar) * (η * (1 - D.P.δ) ^ k) with hW
  have hW0 : 0 < W := mul_pos (add_pos ha hw) (mul_pos hη0 hs)
  have hlim : Tendsto (fun R : ℝ => ∑ j, 2 / (D.P.β j * (aLow D lbar * (η * R))) ^ (1 / D.σ j) + R⁻¹) atTop (𝓝 (0 + 0)) :=
    ((wanted_zero hβ hσ 2).comp ((tendsto_id.const_mul_atTop hη0).const_mul_atTop ha)).add tendsto_inv_atTop_zero
  rw [add_zero] at hlim
  obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ : ∃ m, ((∑ j, 2 / (D.P.β j * (aLow D lbar * (η * (D.prod.top m / m)))) ^ (1 / D.σ j) + (D.prod.top m / m)⁻¹ < W)
      ∧ 0 < m) ∧ m ≤ D.P.K0 :=
    ((((hlim.comp b.top.zero).eventually_lt_const hW0).and self_mem_nhdsWithin).and
      (nhdsWithin_le_nhds (Iic_mem_nhds hK0))).exists
  have hTm : 0 < D.prod.top m := top_pos' b.mreg hm2
  have hms := mul_pos hm2 hs
  have hmsm : m * (1 - D.P.δ) ^ k ≤ m := mul_le_of_le_one_right hm2.le hs1
  set y1 := η * D.prod.top (m * (1 - D.P.δ) ^ k) with hy1
  have hy0 : 0 < y1 := mul_pos hη0 (top_pos' b.mreg hms)
  have hscale : (1 - D.P.δ) ^ k * D.prod.top m ≤ D.prod.top (m * (1 - D.P.δ) ^ k) := by
    have h1 := b.mreg.top_div_anti hms hmsm
    rw [div_le_div_iff₀ hm2 hms] at h1
    exact le_of_mul_le_mul_right (by linarith) hm2
  -- the least that a large holder eats
  obtain ⟨fl, hfl, hflj⟩ : ∃ fl, 0 < fl ∧ ∀ j, (0 < D.ℓ j → fl ≤ lq * D.ℓ j * (wLow D lbar * y1) * (1 - D.P.β j) ^ (1 / (D.σ j - 1)))
      ∧ (D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1 → fl ≤ m * (1 - D.P.δ) ^ k / Fintype.card I * (aLow D lbar * y1 / M)
        * (1 - D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j)) ^ (1 / (D.σ j - 1))) := by
    classical
    have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    obtain ⟨f1, h1, h2⟩ := exists_pos_le (fun j => if 0 < D.ℓ j then lq * D.ℓ j * (wLow D lbar * y1) * (1 - D.P.β j) ^ (1 / (D.σ j - 1)) else 1)
      fun j => by
        split_ifs with h
        · exact mul_pos (mul_pos (mul_pos hlq h) (mul_pos hw hy0)) (Real.rpow_pos_of_pos (by linarith [b.β_lt_one j]) _)
        · exact one_pos
    obtain ⟨f2, h3, h4⟩ := exists_pos_le (fun j => if D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1 then m * (1 - D.P.δ) ^ k / Fintype.card I * (aLow D lbar * y1 / M)
        * (1 - D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j)) ^ (1 / (D.σ j - 1)) else 1)
      fun j => by
        split_ifs with h
        · exact mul_pos (mul_pos (div_pos hms hI) (div_pos (mul_pos ha hy0) hM)) (Real.rpow_pos_of_pos (by linarith) _)
        · exact one_pos
    refine ⟨min f1 f2, lt_min h1 h3, fun j => ⟨fun h => (min_le_left _ _).trans ?_, fun h => (min_le_right _ _).trans ?_⟩⟩
    · simpa only [h, ite_true] using h2 j
    · simpa only [h, ite_true] using h4 j
  -- the ceilings
  set C := 1 + ∑ j, D.P.β j * fl ^ (-D.σ j) / D.prod.top M ^ (-D.σ j) with hC
  have hCj : ∀ j, 0 < D.P.β j * fl ^ (-D.σ j) / D.prod.top M ^ (-D.σ j) := fun j =>
    div_pos (mul_pos (hβ j) (Real.rpow_pos_of_pos hfl _)) (Real.rpow_pos_of_pos hTM _)
  have hC1 : 1 ≤ C := by
    have : 0 ≤ ∑ j, D.P.β j * fl ^ (-D.σ j) / D.prod.top M ^ (-D.σ j) := sum_nonneg fun j _ => (hCj j).le
    linarith
  set G : ℕ → ℝ := fun i => Nat.rec M (fun _ g => C * (D.prod.top M + g)) i with hG
  have hGs : ∀ i, G (i + 1) = C * (D.prod.top M + G i) := fun _ => rfl
  have hGM : ∀ i, M ≤ G i ∧ G i ≤ G (i + 1) := fun i => by
    have step : ∀ i, M ≤ G i → G i ≤ G (i + 1) := fun i h => by
      rw [hGs]
      have h1 : 0 ≤ D.prod.top M + G i := by linarith
      have := mul_le_mul_of_nonneg_right hC1 h1
      linarith
    induction i with
    | zero => exact ⟨le_rfl, step 0 le_rfl⟩
    | succ i ih => exact ⟨ih.1.trans ih.2, step (i + 1) (ih.1.trans ih.2)⟩
  -- the least that claims are worth
  set S := (aLow D lbar + wLow D lbar) * y1 with hS
  have hS0 : 0 < S := mul_pos (add_pos ha hw) hy0
  have hv : Tendsto (fun v : ℝ => ∑ j, 2 * D.prod.top M / (D.P.β j * (aLow D lbar * y1 / v)) ^ (1 / D.σ j) + v) (𝓝[>] 0) (𝓝 (0 + 0)) :=
    ((wanted_zero hβ hσ (2 * D.prod.top M)).comp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (mul_pos ha hy0))).add
      nhdsWithin_le_nhds
  rw [add_zero] at hv
  obtain ⟨v0, ⟨h1, h2⟩, h3⟩ := (((hv.eventually_lt_const hS0).and self_mem_nhdsWithin).and
    (nhdsWithin_le_nhds (Iic_mem_nhds (lt_min hTm hM)))).exists
  refine ⟨m, M, y1, fl, v0, G,
    { m_pos := hm2, m_le := hm3, K0_le := hM2, top_M := by linarith, y1_pos := hy0, y1_le := le_rfl
      m_step := ?_
      fl_pos := hfl, fl_work := fun j => (hflj j).1, fl_hold := fun j => (hflj j).2
      G_ge := fun i => (hGM i).1, G_mono := monotone_nat_of_le_succ fun i => (hGM i).2
      G_step := fun i j => ?_
      v0_pos := h2, v0_top := h3.trans (min_le_left _ _), v0_m := h3.trans (min_le_right _ _), v0_step := h1 }⟩
  · have e : ∑ j, 2 * D.prod.top m / (D.P.β j * (aLow D lbar * (η * D.prod.top m / m))) ^ (1 / D.σ j) + m
        = D.prod.top m * (∑ j, 2 / (D.P.β j * (aLow D lbar * (η * (D.prod.top m / m)))) ^ (1 / D.σ j) + (D.prod.top m / m)⁻¹) := by
      rw [mul_add, mul_sum, inv_div, mul_div_cancel₀ _ hTm.ne', mul_div_assoc η]
      congr 1
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine (mul_lt_mul_of_pos_left hm1 hTm).trans_le ?_
    have := mul_le_mul_of_nonneg_left hscale (mul_pos (add_pos ha hw) hη0).le
    rw [hW, hy1]; linarith
  · have hT := Real.rpow_pos_of_pos hTM (-D.σ j)
    have h4 : D.P.β j * fl ^ (-D.σ j) / D.prod.top M ^ (-D.σ j) < C := by
      have := single_le_sum (f := fun j => D.P.β j * fl ^ (-D.σ j) / D.prod.top M ^ (-D.σ j)) (fun j _ => (hCj j).le) (mem_univ j)
      linarith
    rw [div_lt_iff₀ hT] at h4
    have h5 : 0 < D.prod.top M + G i := by linarith [(hGM i).1]
    have := mul_lt_mul_of_pos_left h4 h5
    rw [hGs]; linarith

end Numbers

/-! ## Accounts in an equilibrium that is read in a band -/

section Held

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype Nd]
  {V : VTree Nd I κ J} {lbar M ch MM vb vt : ℝ} {ψ bl bh : Nd → ℝ} (h : VHypT V lbar M ch ψ)

/-- What claims pay at a node without the worth of old capital: capital's income and the rent that is paid out. -/
noncomputable def flowN (V : VTree Nd I κ J) (ρ : Nd → ℝ → ℝ) (z : Plan Nd) (n : Nd) : ℝ :=
  (V.prod.α - z n 2 * V.lam n) * yN V ρ z n + (rnN V ρ z n - iN V ρ z n)

omit [Fintype Nd] in
theorem payN_eq (ρ q : Nd → ℝ → ℝ) (z : Plan Nd) (v : Nd → ℝ) (n : Nd) :
    payN V ρ q z v n = flowN V ρ z n + oldN V ρ q z v n := rfl

/-- What all claims that come into a node were worth when they were bought, before any reading. -/
def cameIn (V : VTree Nd I κ J) (v : Nd → ℝ) (n : Nd) : ℝ :=
  match V.tr.par n with
  | none => V.P.K0
  | some m => v m

include h

omit [Fintype Nd] in
theorem flow_ge {z : Plan Nd} (hz : z ∈ ZBox V MM ch) (n : Nd) :
    aLow V.toVData lbar * yN V (hold ψ M) z n ≤ flowN V (hold ψ M) z n := by
  have h1 := mul_le_mul_of_nonneg_right (split_pos h hz n).1 (yN_pos h hz n).le
  have h2 := (spN_bounds h hz n (hz n).2.2.2).2.1
  unfold flowN iN aLow
  linarith

omit [Fintype Nd] in
theorem wage_ge {z : Plan Nd} (hz : z ∈ ZBox V MM ch) (n : Nd) :
    wLow V.toVData lbar * yN V (hold ψ M) z n ≤ wgN V (hold ψ M) z n :=
  mul_le_mul_of_nonneg_right (split_pos h hz n).2.1 (yN_pos h hz n).le

omit [Fintype Nd] in
/-- What claims and work are paid, without old capital, is no more than output. -/
theorem goods_top {z : Plan Nd} (hz : z ∈ ZBox V MM ch) (n : Nd) :
    flowN V (hold ψ M) z n + wgN V (hold ψ M) z n ≤ V.prod.top (kN V (hold ψ M) z n) := by
  have hY := (yN_pos h hz n).le
  have h1 := (rnN_bounds h hz n).2
  have h2 := (spN_bounds h hz n (hz n).2.2.2).1
  have h3 := mul_nonneg (h.lam_nonneg n) hY
  have h4 := mul_le_mul_of_nonneg_right h.mreg.shares hY
  have h5 := h.mreg.Y_le_top (cap_pos h hz n) (kN_pos h z n)
  unfold flowN wgN iN
  unfold yN at h1 h3 h4 ⊢
  linarith

variable {z : Plan Nd} {v : Nd → ℝ} {a : I → Nd → ℝ} (hv : VoteEqM V (hold ψ M) (holdV bl bh) z v a)
include hv

omit h in
theorem worth_nonneg (n : Nd) : 0 ≤ v n := by
  rw [hv.clear n]; exact sum_nonneg fun j _ => ((hv.best j).1 n).1

theorem came_sum (n : Nd) : ∑ j, ain (frameM V fun j => crraUtility (V.σ j)) j (a j) n = cameIn V v n := by
  unfold cameIn
  show ∑ j, (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some i => a j i) = _
  rcases V.tr.par n with _ | i
  · show ∑ j, V.x0 j * V.P.K0 = V.P.K0
    rw [← sum_mul, h.x0_sum, one_mul]
  · exact (hv.clear i).symm

theorem came_nonneg (j : I) (n : Nd) : 0 ≤ ain (frameM V fun j => crraUtility (V.σ j)) j (a j) n := by
  show 0 ≤ (match V.tr.par n with
      | none => V.x0 j * V.P.K0
      | some i => a j i)
  rcases V.tr.par n with _ | i
  · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
  · exact ((hv.best j).1 i).1

/-- **All that is eaten at a node.** -/
theorem eaten_sum (n : Nd) :
    ∑ j, cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n
      = payN V (hold ψ M) (holdV bl bh) z v n / vIn V (holdV bl bh) v n * cameIn V v n
        + wgN V (hold ψ M) z n - v n := by
  unfold cN
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, came_sum h hv n, hv.clear n]
  show _ + ∑ j, V.lab j n * wgN V (hold ψ M) z n - _ = _
  rw [← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul]
  rfl

omit h in
theorem eats_le_sum (j : I) (n : Nd) :
    cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n
      ≤ ∑ j, cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n :=
  single_le_sum (f := fun j => cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n) (fun i _ => ((hv.best i).2.1 n).le) (mem_univ j)

variable (B : VBand bl bh vb vt)
include B

omit h in
/-- What old capital is worth is at most what claims are worth, and the floor of the reading. -/
theorem old_le (n : Nd) : oldN V (hold ψ M) (holdV bl bh) z v n ≤ v n + bl n := by
  have h1 := worth_nonneg hv n
  have h2 := B.vb_pos.trans_le (B.lo_ge n)
  have h3 : holdV bl bh n (v n) ≤ v n + bl n :=
    max_le (by linarith) ((min_le_left _ _).trans (by linarith))
  unfold oldN
  split_ifs
  · exact h3
  · exact (min_le_left _ _).trans h3
  · linarith

/-- **What can be eaten after claims that are read at no less than they are worth**: output, and a little. -/
theorem eaten_next (hz : z ∈ ZBox V MM ch) {n k : Nd} (hk : V.tr.par k = some n)
    (hn : v n ≤ holdV bl bh n (v n)) (j : I) :
    cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) k ≤ V.prod.top (kN V (hold ψ M) z k) + bl k := by
  refine (eats_le_sum hv j k).trans ?_
  rw [eaten_sum h hv k]
  have h1 := goods_top h hz k
  have h2 := old_le hv B k
  have hp := (payN_pos h B hz v k).le
  have e1 : cameIn V v k = v n := by unfold cameIn; rw [hk]
  have e2 : vIn V (holdV bl bh) v k = holdV bl bh n (v n) := by unfold vIn; rw [hk]
  have h3 : payN V (hold ψ M) (holdV bl bh) z v k / vIn V (holdV bl bh) v k * cameIn V v k
      ≤ payN V (hold ψ M) (holdV bl bh) z v k := by
    rw [e1, e2, div_mul_eq_mul_div, div_le_iff₀ (holdV_pos B n _)]
    exact mul_le_mul_of_nonneg_left hn hp
  rw [payN_eq] at h3 ⊢
  linarith

/-- **Goods at a node whose claims came in as they are read.** -/
theorem eaten_here {n : Nd} (hn : cameIn V v n = vIn V (holdV bl bh) v n) :
    ∑ j, cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n
      = flowN V (hold ψ M) z n + oldN V (hold ψ M) (holdV bl bh) z v n + wgN V (hold ψ M) z n - v n := by
  rw [eaten_sum h hv n, hn, div_mul_cancel₀ _ (vIn_pos h B v n).ne', payN_eq]

omit B in
/-- **Want at a node falls with the returns that follow (PROVED).** -/
theorem want_le [DecidableEq Nd] {n : Nd}
    (hsum : ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n) {R W : ℝ} (hR : 0 < R) (hW : 0 < W)
    (hr : ∀ k, V.tr.par k = some n → R ≤ (numsM V (hold ψ M) (holdV bl bh) z v).1 k) (j : I)
    (hc : ∀ k, V.tr.par k = some n → cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) k ≤ W) :
    cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n ≤ W / (V.P.β j * R) ^ (1 / V.σ j) := by
  have hσ := h.σ_gt_one j
  have hσ0 : 0 < V.σ j := one_pos.trans hσ
  have hβ := h.reg.β_pos j
  have hpos := (hv.best j).2.1
  have hπ : ∀ n, 0 < (frameM V fun j => crraUtility (V.σ j)).π j n := fun n =>
    mul_pos (pow_pos hβ _) (h.pr_pos n)
  have h1 := euler_numbers hσ0 hσ.ne' hπ h.reg.δ_le_one (hv.best j) (n := n) one_pos
    fun h0 => absurd (show (1 : ℝ) = 0 from h0) one_ne_zero
  refine le_of_rpow_neg hσ0 (hpos n) hW (mul_pos hβ hR) (le_of_mul_le_mul_left ?_ (hπ n))
  refine le_trans ?_ h1
  have e : (frameM V fun j => crraUtility (V.σ j)).π j n * (V.P.β j * R * W ^ (-V.σ j))
      = ∑ k ∈ univ.filter (fun k => V.tr.par k = some n), (V.P.β j ^ V.tr.rank k * V.pr k) * (W ^ (-V.σ j) * R) := by
    rw [← sum_mul, sum_congr rfl fun k hk => by rw [V.tr.rank_par k n (mem_filter.mp hk).2], ← mul_sum, hsum]
    show V.P.β j ^ V.tr.rank n * V.pr n * _ = _
    ring
  rw [e]
  refine sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hπ k).le
  have hk := (mem_filter.mp hk).2
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (hpos k) (hc k hk) (neg_nonpos.mpr hσ0.le)) (hr k hk) hR.le
    (Real.rpow_pos_of_pos (hpos k) _).le

/-- What old capital keeps for its owner: at least its part of what is carried on. -/
theorem old_keeps {k : Nd} (hk : Inner V k) (hM : z k 0 ≤ M) :
    (1 - V.P.δ) * kN V (hold ψ M) z k * holdV bl bh k (v k)
      ≤ oldN V (hold ψ M) (holdV bl bh) z v k * hold ψ M k (z k 0) := by
  have h1 : z k 0 ≤ hold ψ M k (z k 0) := (min_eq_left hM).symm.le.trans (le_max_right _ _)
  have hV := (holdV_pos B k (v k)).le
  have hR : 0 ≤ (1 - V.P.δ) * kN V (hold ψ M) z k := restN_nonneg h z k
  rw [hv.capital k hk] at h1 ⊢
  set H := hold ψ M k (nextK V (hold ψ M) (holdV bl bh) z v k)
  unfold nextK restN at h1
  unfold oldN restN
  rw [ite_eq_left hk]
  split_ifs at h1 ⊢
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hV
  · have h2 := (le_max_left _ _).trans h1
    have h3 := (le_max_right _ _).trans h1
    rcases le_total (holdV bl bh k (v k)) ((1 - V.P.δ) * kN V (hold ψ M) z k) with h4 | h4
    · rw [min_eq_left h4, mul_comm]; exact mul_le_mul_of_nonneg_left h3 hV
    · rw [min_eq_right h4]; exact mul_le_mul_of_nonneg_left h2 hR

/-- **What a large holder eats (PROVED).** A household that comes into a node with one part in `N` of all claims or more eats at least `fl`
there. With work it can live on its pay. Without work it can always not trade: it then owns what wear leaves of its units, whatever claims cost. The bound counts from the node
that is entered, and holds at a last date too. -/
theorem eats_fl [DecidableEq Nd] [Nonempty I] {lq q m y1 fl v0 : ℝ} {G : ℕ → ℝ} {k0 : ℕ}
    (e : Edges V.toVData lbar lq q k0 m M y1 fl v0 G) (b : Base V.toVData lbar) (hz : z ∈ ZBox V MM ch) (hlq : lq ≤ V.lq)
    (hsum : ∀ n, Inner V n → ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hy : ∀ n, y1 ≤ yN V (hold ψ M) z n) (hK : ∀ n, m * (1 - V.P.δ) ^ k0 ≤ kN V (hold ψ M) z n)
    (hM : ∀ n, Inner V n → z n 0 ≤ M) {j : I} (hj : 0 < V.ℓ j ∨ V.P.β j * (1 - V.P.δ) ^ (1 - V.σ j) < 1) {n : Nd}
    (hn : vIn V (holdV bl bh) v n ≤ Fintype.card I * ain (frameM V fun j => crraUtility (V.σ j)) j (a j) n) :
    fl ≤ cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n := by
  classical
  have hσ := h.σ_gt_one j
  have hβ := h.reg.β_pos j
  have hπ : ∀ n, 0 < (frameM V fun j => crraUtility (V.σ j)).π j n := fun n =>
    mul_pos (pow_pos hβ _) (h.pr_pos n)
  have ha := aLow_pos b
  have hw := wLow_pos b
  have hvI := vIn_pos h B v
  have hr : ∀ k, 0 < (numsM V (hold ψ M) (holdV bl bh) z v).1 k := fun k => div_pos (payN_pos h B hz v k) (hvI k)
  have hy' : ∀ k, V.lq * V.ℓ j * (wLow V.toVData lbar * y1) ≤ (numsM V (hold ψ M) (holdV bl bh) z v).2 j k := fun k =>
    mul_le_mul (V.keep.lab_low j k) ((mul_le_mul_of_nonneg_left (hy k) hw.le).trans (wage_ge h hz k))
      (mul_pos hw e.y1_pos).le (lab_nonneg h j k)
  have hy0 : ∀ k, 0 ≤ (numsM V (hold ψ M) (holdV bl bh) z v).2 j k := fun k =>
    (mul_nonneg (mul_nonneg V.keep.lq_pos.le (h.ℓ_nonneg j)) (mul_pos hw e.y1_pos).le).trans (hy' k)
  -- how discounted chances run down a tree
  have hkids : ∀ {g : ℕ → ℝ} {ρ : ℝ}, (∀ t, 0 ≤ g t) → 0 ≤ ρ → (∀ t, V.P.β j * g (t + 1) = ρ * g t) → ∀ k, V.tr.rank n ≤ V.tr.rank k →
      ∑ c ∈ univ.filter (fun c => V.tr.par c = some k), (V.P.β j ^ V.tr.rank c * V.pr c) * g (V.tr.rank c - V.tr.rank n)
        ≤ ρ * ((V.P.β j ^ V.tr.rank k * V.pr k) * g (V.tr.rank k - V.tr.rank n)) := by
    intro g ρ hg0 hρ0 hg k hk
    by_cases hi : Inner V k
    · refine le_of_eq ?_
      rw [sum_congr rfl fun c hc => by
        rw [V.tr.rank_par c k (mem_filter.mp hc).2, Nat.succ_sub hk], ← sum_mul, ← mul_sum, hsum k hi]
      have := hg (V.tr.rank k - V.tr.rank n)
      rw [pow_succ]
      calc _ = V.P.β j ^ V.tr.rank k * V.pr k * (V.P.β j * g (V.tr.rank k - V.tr.rank n + 1)) := by ring
        _ = _ := by rw [this]; ring
    · rw [filter_eq_empty_iff.mpr fun c _ hc => hi ⟨c, hc⟩, sum_empty]
      exact mul_nonneg hρ0 (mul_nonneg (hπ k).le (hg0 _))
  have hrk : ∀ k, Below V.tr n k → V.tr.rank n ≤ V.tr.rank k := fun k hk => by
    induction hk with
    | refl => exact le_rfl
    | step _ hp ih => rw [V.tr.rank_par _ _ hp]; omega
  by_cases hℓ : 0 < V.ℓ j
  · -- live on pay
    set L := lq * V.ℓ j * (wLow V.toVData lbar * y1) with hL
    have hlq0 : 0 < lq := by
      have h1 := (e.fl_pos.trans_le (e.fl_work j hℓ))
      by_contra hneg
      have h2 : lq * V.ℓ j * (wLow V.toVData lbar * y1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hℓ.le) (mul_pos hw e.y1_pos).le
      have h3 : 0 ≤ (1 - V.P.β j) ^ (1 / (V.σ j - 1)) := Real.rpow_nonneg (by linarith [b.β_lt_one j]) _
      exact absurd (h1.trans_le (mul_nonpos_of_nonpos_of_nonneg h2 h3)) (lt_irrefl _)
    have hL0 : 0 < L := mul_pos (mul_pos hlq0 hℓ) (mul_pos hw e.y1_pos)
    refine (e.fl_work j hℓ).trans (branch_floor (pl := fun _ => 0) (low := fun _ => L) hσ hπ (fun _ => rfl) (hv.best j)
      (b.β_lt_one j) (fun _ => le_rfl) (fun _ _ => hL0) (fun k _ => ?_) fun k hk => ?_)
    · have h1 : L ≤ (numsM V (hold ψ M) (holdV bl bh) z v).2 j k :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlq hℓ.le) (mul_pos hw e.y1_pos).le).trans (hy' k)
      have h2 : 0 ≤ if k = n then ain (frameM V fun j => crraUtility (V.σ j)) j (a j) n
          else ain (frameM V fun j => crraUtility (V.σ j)) j (fun _ => 0) k := by
        split_ifs
        · exact came_nonneg h hv j n
        · show 0 ≤ (match V.tr.par k with
            | none => V.x0 j * V.P.K0
            | some i => 0)
          rcases V.tr.par k with _ | i
          · exact mul_nonneg (h.x0_nonneg j) h.reg.K0_pos.le
          · exact le_rfl
      have := mul_nonneg (hr k).le h2
      linarith
    · exact hkids (g := fun _ => L ^ (1 - V.σ j)) (fun _ => (Real.rpow_pos_of_pos hL0 _).le) hβ.le (fun _ => rfl) k (hrk k hk)
  · -- never trade
    have hj := hj.resolve_left hℓ
    set s := 1 - V.P.δ with hs
    have hs0 : 0 < s := by rw [hs]; linarith [b.δ_lt_one]
    have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
    have hMp := M_pos h
    set θ := ain (frameM V fun j => crraUtility (V.σ j)) j (a j) n / vIn V (holdV bl bh) v n with hθ
    have hθ1 : 1 / Fintype.card I ≤ θ := by
      rw [hθ, div_le_div_iff₀ hI (hvI n)]; linarith
    have hm0 : 0 < m * s ^ k0 := mul_pos e.m_pos (pow_pos hs0 _)
    set c0 := m * s ^ k0 / Fintype.card I * (aLow V.toVData lbar * y1 / M) with hc0
    have hc00 : 0 < c0 := mul_pos (div_pos hm0 hI) (div_pos (mul_pos ha e.y1_pos) hMp)
    set U : Nd → ℝ := fun k => θ * kN V (hold ψ M) z n * s ^ (V.tr.rank k - V.tr.rank n) with hU
    have hθ0 : 0 < θ := (div_pos one_pos hI).trans_le hθ1
    have hU0 : ∀ k, 0 < U k := fun k => mul_pos (mul_pos hθ0 (kN_pos h z n)) (pow_pos hs0 _)
    set pl : Nd → ℝ := fun k => if Inner V k then U k * s * holdV bl bh k (v k) / hold ψ M k (z k 0) else 0 with hpl
    have hpl0 : ∀ k, 0 ≤ pl k := fun k => by
      simp only [hpl]
      split_ifs
      · exact div_nonneg (mul_nonneg (mul_nonneg (hU0 k).le hs0.le) (holdV_pos B k _).le) (hold_pos h k _).le
      · exact le_rfl
    have hbring : ∀ k, Below V.tr n k → (if k = n then ain (frameM V fun j => crraUtility (V.σ j)) j (a j) n
        else ain (frameM V fun j => crraUtility (V.σ j)) j pl k) = vIn V (holdV bl bh) v k * (U k / kN V (hold ψ M) z k) := fun k hk => by
      cases hk with
      | refl =>
        rw [ite_eq_left rfl]
        simp only [hU, Nat.sub_self, pow_zero, mul_one]
        rw [mul_div_cancel_right₀ _ (kN_pos h z n).ne', hθ, mul_div_cancel₀ _ (hvI n).ne']
      | step hm hp =>
        rename_i i
        have hkn : k ≠ n := by
          rintro rfl; have := hrk i hm; have := V.tr.rank_par _ _ hp; omega
        rw [ite_eq_right hkn]
        have e1 : ain (frameM V fun j => crraUtility (V.σ j)) j pl k = pl i := by
          show (match V.tr.par k with
            | none => V.x0 j * V.P.K0
            | some i => pl i) = _
          rw [hp]
        have e2 : vIn V (holdV bl bh) v k = holdV bl bh i (v i) := by unfold vIn; rw [hp]
        have e3 : kN V (hold ψ M) z k = hold ψ M i (z i 0) := by unfold kN; rw [hp]
        have e4 : U k = U i * s := by
          simp only [hU]; rw [V.tr.rank_par _ _ hp, Nat.succ_sub (hrk i hm), pow_succ]; ring
        rw [e1, e2, e3, e4]
        simp only [hpl]
        rw [ite_eq_left (show Inner V i from ⟨k, hp⟩)]
        ring
    have hρ0 : 0 ≤ V.P.β j * s ^ (1 - V.σ j) := mul_nonneg hβ.le (Real.rpow_pos_of_pos hs0 _).le
    have key := branch_floor (pl := pl) (low := fun k => c0 * s ^ (V.tr.rank k - V.tr.rank n)) hσ hπ (fun _ => rfl) (hv.best j)
      hj hpl0 (n := n) (fun k _ => mul_pos hc00 (pow_pos hs0 _)) (fun k hk => ?_) fun k hk => ?_
    · simp only [Nat.sub_self, pow_zero, mul_one] at key
      exact (e.fl_hold j hj).trans key
    · have hKk := kN_pos h z k
      show _ ≤ payN V (hold ψ M) (holdV bl bh) z v k / vIn V (holdV bl bh) v k * _ + _ - _
      refine le_trans ?_ (sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_left (hbring k hk).ge (hr k).le) le_rfl) _)
      show _ ≤ payN V (hold ψ M) (holdV bl bh) z v k / vIn V (holdV bl bh) v k * (vIn V (holdV bl bh) v k * (U k / kN V (hold ψ M) z k)) + _ - _
      rw [← mul_assoc, div_mul_cancel₀ _ (hvI k).ne', payN_eq, add_mul]
      have g1 : c0 * s ^ (V.tr.rank k - V.tr.rank n) ≤ flowN V (hold ψ M) z k * (U k / kN V (hold ψ M) z k) := by
        have f1 : aLow V.toVData lbar * y1 ≤ flowN V (hold ψ M) z k :=
          (mul_le_mul_of_nonneg_left (hy k) ha.le).trans (flow_ge h hz k)
        have f2 : m * s ^ k0 / Fintype.card I * s ^ (V.tr.rank k - V.tr.rank n) ≤ U k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_pos hs0 _).le
          rw [div_eq_mul_one_div, mul_comm]
          exact mul_le_mul hθ1 (hK n) hm0.le hθ0.le
        have f3 : U k / M ≤ U k / kN V (hold ψ M) z k := div_le_div_of_nonneg_left (hU0 k).le hKk (kN_mem h z k).2
        calc c0 * s ^ (V.tr.rank k - V.tr.rank n)
            = aLow V.toVData lbar * y1 * ((m * s ^ k0 / Fintype.card I * s ^ (V.tr.rank k - V.tr.rank n)) / M) := by rw [hc0]; ring
          _ ≤ flowN V (hold ψ M) z k * (U k / kN V (hold ψ M) z k) :=
            mul_le_mul f1 ((div_le_div_of_nonneg_right f2 hMp.le).trans f3)
              (div_nonneg (mul_nonneg (div_pos hm0 hI).le (pow_pos hs0 _).le) hMp.le) ((mul_pos ha e.y1_pos).le.trans f1)
      have g2 : pl k ≤ oldN V (hold ψ M) (holdV bl bh) z v k * (U k / kN V (hold ψ M) z k) := by
        simp only [hpl]
        split_ifs with hi
        · have f1 := old_keeps h hv B hi (hM k hi)
          rw [mul_div_assoc', div_le_div_iff₀ (hold_pos h k _) hKk]
          have := mul_le_mul_of_nonneg_left f1 (hU0 k).le
          linarith
        · exact mul_nonneg (oldN_mem h B z v k).1 (div_pos (hU0 k) hKk).le
      have g3 := hy0 k
      show _ ≤ _ + _ + (numsM V (hold ψ M) (holdV bl bh) z v).2 j k - pl k
      linarith
    · refine hkids (g := fun t => (c0 * s ^ t) ^ (1 - V.σ j)) (fun t => (Real.rpow_pos_of_pos (mul_pos hc00 (pow_pos hs0 _)) _).le)
        hρ0 (fun t => ?_) k (hrk k hk)
      show V.P.β j * (c0 * s ^ (t + 1)) ^ (1 - V.σ j) = _
      rw [pow_succ, ← mul_assoc, Real.mul_rpow (mul_pos hc00 (pow_pos hs0 _)).le hs0.le]
      ring

end Held

/-! ## The band is never left -/

section Range

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype Nd]

open Classical in
/-- The most that all claims are read at when they leave a node: `M` where financing is open, and one of the ceilings where it is shut. -/
noncomputable def topV (V : VTree Nd I κ J) (M : ℝ) (G : ℕ → ℝ) (k : ℕ) (n : Nd) : ℝ :=
  if V.kap n = 1 then M else G (k + 1 - row V.tr V.kap n)

omit [Fintype Nd] in
theorem band_ok {V : VTree Nd I κ J} {lbar lq q m M y1 fl v0 : ℝ} {G : ℕ → ℝ} {k : ℕ}
    (e : Edges V.toVData lbar lq q k m M y1 fl v0 G) :
    VBand (fun _ : Nd => v0) (topV V M G k) v0 (G (k + 1)) where
  vb_pos := e.v0_pos
  vb_le := e.v0_m.trans (e.G_ge _)
  lo_ge := fun _ => le_rfl
  le := fun n => by
    unfold topV; split_ifs
    · exact e.v0_m
    · exact e.v0_m.trans (e.G_ge _)
  hi_le := fun n => by
    unfold topV; split_ifs
    · exact e.G_ge _
    · exact e.G_mono (Nat.sub_le _ _)

variable [DecidableEq Nd] [Nonempty I]

/-- **The band is never left (PROVED).** Take an equilibrium with a market for claims in which capital and the worth of claims are read in the
band. Then at every node that has a next date, capital carried out is at least `m (1-δ)^row` and at most `M`, and all claims are worth at least `v0`, and at most
what the band says. At a last date claims are worth nothing. No return uses the reading there. -/
theorem claims_range {V : VTree Nd I κ J} {lbar M ch MM lq q m y1 fl v0 : ℝ} {G : ℕ → ℝ} {k : ℕ}
    (b : Base V.toVData lbar) (hq : 0 < q) (hq1 : q ≤ 1) (e : Edges V.toVData lbar lq q k m M y1 fl v0 G) (hlq : lq ≤ V.lq)
    (h : VHypT V lbar M ch fun _ => m * (1 - V.P.δ) ^ k)
    (hrow : ∀ n, row V.tr V.kap n ≤ k)
    (hsum : ∀ n, Inner V n → ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), V.pr c = V.pr n)
    (hj : ∀ j, 0 < V.ℓ j ∨ V.P.β j * (1 - V.P.δ) ^ (1 - V.σ j) < 1)
    {z : Plan Nd} {v : Nd → ℝ} {a : I → Nd → ℝ} (hz : z ∈ ZBox V MM ch) (hcap : ∀ n, q * V.prod.D ((1 - V.P.δ) ^ k * m) ≤ cap V z n)
    (hv : VoteEqM V (hold (fun _ => m * (1 - V.P.δ) ^ k) M) (holdV (fun _ => v0) (topV V M G k)) z v a) :
    ∀ n, Inner V n → (v0 ≤ v n ∧ v n ≤ topV V M G k n) ∧ m * (1 - V.P.δ) ^ row V.tr V.kap n ≤ z n 0 ∧ z n 0 ≤ M := by
  have B := band_ok (V := V) e
  set ψ : Nd → ℝ := fun _ => m * (1 - V.P.δ) ^ k with hψ
  set bh := topV V M G k with hbh
  set bl : Nd → ℝ := fun _ => v0 with hbl
  have hd : 0 < 1 - V.P.δ := by linarith [b.δ_lt_one]
  have hd1 : 1 - V.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hs := pow_pos hd k
  have hs1 : (1 - V.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have ha := aLow_pos b
  have hw := wLow_pos b
  have hM := M_pos h
  have hTM : 0 < V.prod.top M := top_pos' b.mreg hM
  have hms := mul_pos e.m_pos hs
  have hmsm : m * (1 - V.P.δ) ^ k ≤ m := mul_le_of_le_one_right e.m_pos.le hs1
  have hmM : m ≤ M := e.m_le.trans e.K0_le
  have hη := Real.rpow_pos_of_pos (mul_pos hq hs) V.prod.g
  have hTm : 0 < V.prod.top m := top_pos' b.mreg e.m_pos
  have hTmM : V.prod.top m ≤ V.prod.top M := b.mreg.top_mono e.m_pos hmM
  have hI : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  -- output, capital and what is carried out
  have hK : ∀ n, m * (1 - V.P.δ) ^ k ≤ kN V (hold ψ M) z n := fun n => by
    refine le_trans ?_ (kN_mem h z n).1
    unfold kFl
    rcases V.tr.par n with _ | i
    · exact hmsm.trans e.m_le
    · exact le_rfl
  have hout : ∀ n x, 0 < x → x ≤ kN V (hold ψ M) z n → x ≤ m →
      (q * (1 - V.P.δ) ^ k) ^ V.prod.g * V.prod.top x ≤ yN V (hold ψ M) z n := fun n x hx hxK hxm =>
    least_output b.mreg b.top hx hxK hxm hq hq1 hs hs1 (hcap n)
  have hy : ∀ n, y1 ≤ yN V (hold ψ M) z n := fun n => e.y1_le.trans (hout n _ hms (hK n) hmsm)
  have hzM : ∀ n, Inner V n → z n 0 ≤ M := fun n hn => by
    rw [hv.capital n hn]
    have h1 : restN V (hold ψ M) z n ≤ M :=
      (mul_le_of_le_one_left (kN_pos h z n).le hd1).trans (kN_mem h z n).2
    unfold nextK
    split_ifs with h0
    · exact h1
    · refine max_le ((holdV_mem B n _).2.trans ?_) h1
      have h2 := (h.kap_open n).resolve_left h0
      simp only [hbh, topV, h2, ite_true]; exact le_rfl
  have hhold : ∀ n, Inner V n → z n 0 ≤ hold ψ M n (z n 0) := fun n hn => (min_eq_left (hzM n hn)).symm.le.trans (le_max_right _ _)
  have hflow : ∀ n, aLow V.toVData lbar * y1 ≤ flowN V (hold ψ M) z n := fun n =>
    (mul_le_mul_of_nonneg_left (hy n) ha.le).trans (flow_ge h hz n)
  have hgoods : ∀ n, (aLow V.toVData lbar + wLow V.toVData lbar) * y1 ≤ flowN V (hold ψ M) z n + wgN V (hold ψ M) z n := fun n => by
    have := (mul_le_mul_of_nonneg_left (hy n) hw.le).trans (wage_ge h hz n)
    linarith [hflow n]
  have htop : ∀ n, V.prod.top (kN V (hold ψ M) z n) ≤ V.prod.top M := fun n =>
    b.mreg.top_mono (kN_pos h z n) (kN_mem h z n).2
  have hold0 := fun n => (oldN_mem h B z v n).1
  have hv0 : ∀ n, 0 ≤ v n := worth_nonneg hv
  have hret : ∀ {n c}, V.tr.par c = some n → (numsM V (hold ψ M) (holdV bl bh) z v).1 c
      = (flowN V (hold ψ M) z c + oldN V (hold ψ M) (holdV bl bh) z v c) / holdV bl bh n (v n) := fun {n c} hc => by
    show payN V _ _ z v c / vIn V _ v c = _
    have : vIn V (holdV bl bh) v c = holdV bl bh n (v n) := by unfold vIn; rw [hc]
    rw [this, payN_eq]
  -- one node, when what came in is as it was read
  have step : ∀ n, cameIn V v n = vIn V (holdV bl bh) v n →
      m * (1 - V.P.δ) ^ rowBefore V.tr V.kap n ≤ kN V (hold ψ M) z n → Inner V n →
      (v0 ≤ v n ∧ v n ≤ bh n) ∧ m * (1 - V.P.δ) ^ row V.tr V.kap n ≤ z n 0 ∧ z n 0 ≤ M := by
    intro n hin hKn hn
    have hsumn := hsum n hn
    have here := eaten_here h hv B (n := n) hin
    have hpos := fun j => (hv.best j).2.1
    have hsp : 0 < ∑ j, cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
        (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n := sum_pos (fun j _ => hpos j n) univ_nonempty
    -- the most
    have hA : v n ≤ bh n := by
      rcases h.kap_open n with h0 | h0
      · -- financing is shut
        have h01 : V.kap n ≠ 1 := by rw [h0]; exact zero_ne_one
        have hr1 : row V.tr V.kap n = rowBefore V.tr V.kap n + 1 := by rw [row_eq]; exact ite_eq_right h01
        have hrk := hrow n
        set i := k - row V.tr V.kap n with hi
        have hbn : bh n = G (i + 1) := by
          simp only [hbh, topV, h01, ite_false]; congr 1; omega
        by_contra hneg
        push Not at hneg
        have hH0 : 0 < bh n := by rw [hbn]; exact hM.trans_le (e.G_ge _)
        have hVh : holdV bl bh n (v n) = bh n := by
          unfold holdV; rw [min_eq_right hneg.le, max_eq_right (B.le n)]
        obtain ⟨j, -, hjm⟩ := exists_max_image univ (fun j => a j n) univ_nonempty
        have hbig : v n ≤ Fintype.card I * a j n := by
          rw [hv.clear n]
          have := sum_le_card_nsmul univ (fun j => a j n) (a j n) fun i hi => hjm i hi
          simpa [nsmul_eq_mul] using this
        have haj : 0 < a j n := by
          by_contra h1
          have := mul_nonpos_of_nonneg_of_nonpos hI.le (not_lt.mp h1)
          linarith
        have hσ := h.σ_gt_one j
        have hσ0 : 0 < V.σ j := one_pos.trans hσ
        have hβ := h.reg.β_pos j
        have hπ : ∀ n, 0 < (frameM V fun j => crraUtility (V.σ j)).π j n := fun n =>
          mul_pos (pow_pos hβ _) (h.pr_pos n)
        have hE := euler_spend hσ0 hσ.ne' hπ (fun _ => rfl) (hv.best j) haj
        have hTG : 0 < V.prod.top M + G i := by linarith [e.G_ge i]
        have hkid : ∀ c, V.tr.par c = some n → fl ≤ cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
            (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) c ∧
            (numsM V (hold ψ M) (holdV bl bh) z v).1 c ≤ (V.prod.top M + G i) / bh n := fun c hc => by
          constructor
          · refine eats_fl h hv B e b hz hlq hsum hy hK hzM (hj j) ?_
            have e1 : vIn V (holdV bl bh) v c = bh n := by unfold vIn; rw [hc]; exact hVh
            have e2 : ain (frameM V fun j => crraUtility (V.σ j)) j (a j) c = a j n := by
              show (match V.tr.par c with
                | none => V.x0 j * V.P.K0
                | some i => a j i) = _
              rw [hc]
            rw [e1, e2]; exact hneg.le.trans hbig
          · rw [hret hc, hVh]
            refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) hH0.le
            · have := goods_top h hz c
              have := (mul_pos hw e.y1_pos).le.trans ((mul_le_mul_of_nonneg_left (hy c) hw.le).trans (wage_ge h hz c))
              linarith [htop c]
            · have hbc : bh c ≤ G i := by
                simp only [hbh, topV]
                split_ifs with hc1
                · exact e.G_ge i
                · refine e.G_mono ?_
                  have : row V.tr V.kap c = row V.tr V.kap n + 1 := by
                    rw [row_eq, ite_eq_right hc1]; unfold rowBefore; rw [hc]
                  omega
              have hh := (holdV_mem B c (v c)).2.trans hbc
              unfold oldN
              split_ifs
              · exact hh
              · exact (min_le_left _ _).trans hh
              · exact hM.le.trans (e.G_ge i)
        have hcT : cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
            (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) n ≤ V.prod.top M := by
          refine (eats_le_sum hv j n).trans ?_
          rw [here]
          have e1 : oldN V (hold ψ M) (holdV bl bh) z v n = bh n := by
            unfold oldN; rw [ite_eq_left hn, ite_eq_left h0, hVh]
          linarith [goods_top h hz n, htop n]
        have h1 : V.P.β j ^ V.tr.rank n * V.pr n * V.prod.top M ^ (-V.σ j)
            ≤ V.P.β j ^ V.tr.rank n * V.pr n * (V.P.β j * (fl ^ (-V.σ j) * ((V.prod.top M + G i) / bh n))) := by
          refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hpos j n) hcT (neg_nonpos.mpr hσ0.le)) (hπ n).le).trans
            (hE.trans ?_)
          have e2 : V.P.β j ^ V.tr.rank n * V.pr n * (V.P.β j * (fl ^ (-V.σ j) * ((V.prod.top M + G i) / bh n)))
              = ∑ c ∈ univ.filter (fun c => V.tr.par c = some n), (V.P.β j ^ V.tr.rank c * V.pr c)
                * (fl ^ (-V.σ j) * ((V.prod.top M + G i) / bh n)) := by
            rw [← sum_mul, sum_congr rfl fun c hc => by rw [V.tr.rank_par c n (mem_filter.mp hc).2], ← mul_sum, hsumn]
            ring
          rw [e2]
          refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (hπ c).le
          obtain ⟨g1, g2⟩ := hkid c (mem_filter.mp hc).2
          exact mul_le_mul (Real.rpow_le_rpow_of_nonpos e.fl_pos g1 (neg_nonpos.mpr hσ0.le)) g2
            (div_pos (payN_pos h B hz v c) (vIn_pos h B v c)).le (Real.rpow_pos_of_pos e.fl_pos _).le
        have h2 := le_of_mul_le_mul_left h1 (hπ n)
        have h3 := e.G_step i j
        rw [← hbn] at h3
        have h4 : V.P.β j * (fl ^ (-V.σ j) * ((V.prod.top M + G i) / bh n))
            = V.P.β j * (V.prod.top M + G i) * fl ^ (-V.σ j) / bh n := by ring
        rw [h4, le_div_iff₀ hH0] at h2
        linarith
      · -- financing is open: goods alone
        have h00 : V.kap n ≠ 0 := by rw [h0]; exact one_ne_zero
        have e1 : bh n = M := by simp only [hbh, topV, h0, ite_true]
        rw [here] at hsp
        have h1 : oldN V (hold ψ M) (holdV bl bh) z v n ≤ (1 - V.P.δ) * M := by
          unfold oldN
          rw [ite_eq_left hn, ite_eq_right h00]
          exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (kN_mem h z n).2 hd.le)
        rw [e1]
        linarith [goods_top h hz n, htop n, e.top_M]
    -- a bound from above on what is eaten, against goods
    have hclash : ∀ {W R x : ℝ}, 0 < W → 0 < R → v n ≤ x →
        (∀ c, V.tr.par c = some n → R ≤ (numsM V (hold ψ M) (holdV bl bh) z v).1 c) →
        (∀ j c, V.tr.par c = some n → cN (frameM V fun j => crraUtility (V.σ j)) (numsM V (hold ψ M) (holdV bl bh) z v).1
          (numsM V (hold ψ M) (holdV bl bh) z v).2 j (a j) c ≤ W) →
        (aLow V.toVData lbar + wLow V.toVData lbar) * y1 ≤ ∑ j, W / (V.P.β j * R) ^ (1 / V.σ j) + x := by
      intro W R x hW hR hx hr hc
      have h1 := sum_le_sum fun j (_ : j ∈ univ) => want_le h hv hsumn hR hW hr j (hc j)
      rw [here] at h1
      linarith [hgoods n, hold0 n]
    -- the least that claims are worth
    have hBb : v0 ≤ v n := by
      by_contra hneg
      push Not at hneg
      have hVh : holdV bl bh n (v n) = v0 := max_eq_left ((min_le_left _ _).trans hneg.le)
      have h1 := hclash (W := 2 * V.prod.top M) (R := aLow V.toVData lbar * y1 / v0) (by linarith)
        (div_pos (mul_pos ha e.y1_pos) e.v0_pos) hneg.le (fun c hc => by
          rw [hret hc, hVh]
          exact div_le_div_of_nonneg_right (by linarith [hflow c, hold0 c]) e.v0_pos.le)
        fun j c hc => by
          have := eaten_next h hv B hz hc (by rw [hVh]; exact hneg.le) j
          have h2 := htop c
          have h3 := e.v0_top
          simp only [hbl] at this
          linarith
      linarith [e.v0_step]
    -- the least capital
    refine ⟨⟨hBb, hA⟩, ?_, hzM n hn⟩
    have hKe := hv.capital n hn
    rcases h.kap_open n with h0 | h0
    · have h01 : V.kap n ≠ 1 := by rw [h0]; exact zero_ne_one
      have hr1 : row V.tr V.kap n = rowBefore V.tr V.kap n + 1 := by rw [row_eq]; exact ite_eq_right h01
      rw [hKe, hr1, pow_succ]
      unfold nextK restN
      rw [ite_eq_left h0]
      have := mul_le_mul_of_nonneg_left hKn hd.le
      linarith
    · have h00 : V.kap n ≠ 0 := by rw [h0]; exact one_ne_zero
      have hr1 : row V.tr V.kap n = 0 := by rw [row_eq]; exact ite_eq_left h0
      rw [hr1, pow_zero, mul_one]
      by_contra hneg
      push Not at hneg
      set X := hold ψ M n (z n 0) with hX
      have hXm : X ≤ m := max_le hmsm ((min_le_left _ _).trans hneg.le)
      have hX0 : 0 < X := hold_pos h n _
      have hVz : holdV bl bh n (v n) ≤ z n 0 := by
        rw [hKe]; unfold nextK; rw [ite_eq_right h00]; exact le_max_left _ _
      have hVX := hVz.trans (hhold n hn)
      have hvh : v n ≤ holdV bl bh n (v n) := by
        unfold holdV; rw [min_eq_left hA]; exact le_max_right _ _
      have hkX : ∀ c, V.tr.par c = some n → kN V (hold ψ M) z c = X := fun c hc => by unfold kN; rw [hc]
      have h1 := hclash (W := 2 * V.prod.top m)
        (R := aLow V.toVData lbar * ((q * (1 - V.P.δ) ^ k) ^ V.prod.g * V.prod.top m / m)) (by linarith)
        (mul_pos ha (div_pos (mul_pos hη hTm) e.m_pos)) (hvh.trans (hVz.trans hneg.le)) (fun c hc => by
          rw [hret hc]
          have g1 := hout c X hX0 (hkX c hc).ge hXm
          have g2 := (mul_le_mul_of_nonneg_left g1 ha.le).trans (flow_ge h hz c)
          have g3 := b.mreg.top_div_anti hX0 hXm
          have hF : 0 < aLow V.toVData lbar * ((q * (1 - V.P.δ) ^ k) ^ V.prod.g * V.prod.top X) :=
            mul_pos ha (mul_pos hη (top_pos' b.mreg hX0))
          calc aLow V.toVData lbar * ((q * (1 - V.P.δ) ^ k) ^ V.prod.g * V.prod.top m / m)
              = aLow V.toVData lbar * (q * (1 - V.P.δ) ^ k) ^ V.prod.g * (V.prod.top m / m) := by ring
            _ ≤ aLow V.toVData lbar * (q * (1 - V.P.δ) ^ k) ^ V.prod.g * (V.prod.top X / X) :=
              mul_le_mul_of_nonneg_left g3 (mul_pos ha hη).le
            _ = aLow V.toVData lbar * ((q * (1 - V.P.δ) ^ k) ^ V.prod.g * V.prod.top X) / X := by ring
            _ ≤ (flowN V (hold ψ M) z c + oldN V (hold ψ M) (holdV bl bh) z v c) / holdV bl bh n (v n) :=
              div_le_div₀ (by linarith [hold0 c]) (by linarith [hold0 c]) (holdV_pos B n _) hVX)
        fun j c hc => by
          have := eaten_next h hv B hz hc hvh j
          rw [hkX c hc] at this
          have h2 := b.mreg.top_mono hX0 hXm
          have h3 := e.v0_top
          simp only [hbl] at this
          linarith
      linarith [e.m_step]
  -- from the start on
  refine Tree.induction V.tr _ (fun n hn => step n ?_ ?_) fun n i hi ih => step n ?_ ?_
  · unfold cameIn vIn; rw [hn]
  · unfold rowBefore kN; rw [hn]; simpa using e.m_le
  · obtain ⟨⟨h1, h2⟩, -⟩ := ih ⟨n, hi⟩
    unfold cameIn vIn; rw [hi]
    show v i = max (bl i) (min (v i) (bh i))
    rw [min_eq_left h2, max_eq_right h1]
  · obtain ⟨-, h1, -⟩ := ih ⟨n, hi⟩
    unfold rowBefore kN; rw [hi]
    exact h1.trans (hhold i ⟨n, hi⟩)

omit [Nonempty I] in
/-- **After a last date claims are worth nothing (PROVED).** -/
theorem last_zero {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ} (h : VHypT V lbar M ch ψ) {ρ q : Nd → ℝ → ℝ} {z : Plan Nd} {v : Nd → ℝ}
    {a : I → Nd → ℝ} (hv : VoteEqM V ρ q z v a) {n : Nd} (hn : ¬ Inner V n) : v n = 0 := by
  rw [hv.clear n]
  refine sum_eq_zero fun j _ => ?_
  by_contra hne
  have hσ := h.σ_gt_one j
  have hπ : ∀ n, 0 < (frameM V fun j => crraUtility (V.σ j)).π j n := fun n =>
    mul_pos (pow_pos (h.reg.β_pos j) _) (h.pr_pos n)
  have h1 := euler_spend (one_pos.trans hσ) hσ.ne' hπ (fun _ => rfl) (hv.best j)
    (lt_of_le_of_ne ((hv.best j).1 n).1 (Ne.symm hne))
  have he : univ.filter (fun c => (frameM V fun j => crraUtility (V.σ j)).tr.par c = some n) = ∅ :=
    filter_eq_empty_iff.mpr fun c _ hc => hn ⟨c, hc⟩
  rw [he, sum_empty] at h1
  exact absurd h1 (not_le.mpr (mul_pos (hπ n) (Real.rpow_pos_of_pos ((hv.best j).2.1 n) _)))

end Range

/-! ## Inside the band the reading changes nothing -/

section Plain

variable {Nd I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J] [Fintype Nd]
  {V : VTree Nd I κ J} {M : ℝ} {ψ bl bh : Nd → ℝ} {z : Plan Nd} {v : Nd → ℝ}
  (hr : ∀ n, Inner V n → (bl n ≤ v n ∧ v n ≤ bh n) ∧ ψ n ≤ z n 0 ∧ z n 0 ≤ M)
include hr

omit [Fintype Nd] in
/-- **Inside the band every number is the economy's own (PROVED).** -/
theorem market_plain (a : I → Nd → ℝ) :
    numsM V (hold ψ M) (holdV bl bh) z v = numsM V plain plain z v ∧
    (∀ n, Inner V n → nextK V (hold ψ M) (holdV bl bh) z v n = nextK V plain plain z v n) ∧
    capOut V (hold ψ M) z = capOut V plain z ∧
    xM V (holdV bl bh) v a = xM V plain v a ∧
    ySplitM V (hold ψ M) (holdV bl bh) z v a = ySplitM V plain plain z v a ∧
    yInvM V (hold ψ M) (holdV bl bh) z v a = yInvM V plain plain z v a ∧
    muM V (hold ψ M) (holdV bl bh) z v a = muM V plain plain z v a ∧
    dSplitM V (hold ψ M) (holdV bl bh) z v a = dSplitM V plain plain z v a ∧
    mIncM V (hold ψ M) (holdV bl bh) z v a = mIncM V plain plain z v a := by
  have hr' : ∀ n, Inner V n → ψ n ≤ z n 0 ∧ z n 0 ≤ M := fun n hn => (hr n hn).2
  have hq : ∀ n, Inner V n → holdV bl bh n (v n) = plain n (v n) := fun n hn => by
    unfold holdV; rw [min_eq_left (hr n hn).1.2, max_eq_right (hr n hn).1.1]; rfl
  have hk := kN_plain (V := V) hr'
  have hs := spN_plain (V := V) hr'
  have hi : iN V (hold ψ M) z = iN V plain z := by funext n; unfold iN; rw [hs]
  have hy : yN V (hold ψ M) z = yN V plain z := by funext n; unfold yN; rw [hk]
  have hrn : rnN V (hold ψ M) z = rnN V plain z := by funext n; unfold rnN; rw [hk]
  have hw : wgN V (hold ψ M) z = wgN V plain z := by funext n; unfold wgN; rw [hy]
  have hrs : restN V (hold ψ M) z = restN V plain z := by funext n; unfold restN; rw [hk]
  have hnx : ∀ n, Inner V n → nextK V (hold ψ M) (holdV bl bh) z v n = nextK V plain plain z v n := fun n hn => by
    unfold nextK; rw [hrs, hq n hn]
  have hol : oldN V (hold ψ M) (holdV bl bh) z v = oldN V plain plain z v := by
    funext n; unfold oldN
    by_cases hn : Inner V n
    · simp only [ite_eq_left hn]; rw [hrs, hq n hn]
    · simp only [ite_eq_right hn]
  have hvi : vIn V (holdV bl bh) v = vIn V plain v := by
    funext n; unfold vIn
    rcases hp : V.tr.par n with _ | m
    · rfl
    · exact hq m ⟨n, hp⟩
  have hpa : payN V (hold ψ M) (holdV bl bh) z v = payN V plain plain z v := by
    funext n; unfold payN; rw [hy, hrn, hi, hol]
  have hn : numsM V (hold ψ M) (holdV bl bh) z v = numsM V plain plain z v := by unfold numsM; rw [hpa, hvi, hw]
  have hx : xM V (holdV bl bh) v a = xM V plain v a := by funext n j; unfold xM; rw [hvi]
  have ho : capOut V (hold ψ M) z = capOut V plain z := by funext n; unfold capOut; rw [hi]
  have ht : capTh V (hold ψ M) z = capTh V plain z := by funext n θ; unfold capTh; rw [hs]
  have hinc : incM V (hold ψ M) (holdV bl bh) z v a = incM V plain plain z v a := by
    funext j k C; unfold incM; rw [hx, hk]
  have h1 : ySplitM V (hold ψ M) (holdV bl bh) z v a = ySplitM V plain plain z v a := by
    funext n τ j k; unfold ySplitM; rw [hn, hy, hx]
  have h2 : yInvM V (hold ψ M) (holdV bl bh) z v a = yInvM V plain plain z v a := by
    funext n θ j k; unfold yInvM; rw [hn, hx, hi, hs, hinc, ht]
  have hmu : muM V (hold ψ M) (holdV bl bh) z v a = muM V plain plain z v a := by funext j n; unfold muM; rw [hn]
  have hd1 : dSplitM V (hold ψ M) (holdV bl bh) z v a = dSplitM V plain plain z v a := by
    funext n j; unfold dSplitM; rw [hmu, hx]
  have hmp : CompleteLoopVoteTree.mpc V (hold ψ M) z = CompleteLoopVoteTree.mpc V plain z := by
    funext k; unfold CompleteLoopVoteTree.mpc; rw [hk]
  have hmi : mIncM V (hold ψ M) (holdV bl bh) z v a = mIncM V plain plain z v a := by
    funext k j; unfold mIncM; rw [hx, hmp]
  exact ⟨hn, hnx, ho, hx, h1, h2, hmu, hd1, hmi⟩

/-- **When capital and the worth of claims stay in the band, the reading changes nothing (PROVED).** -/
theorem market_hold_iff {a : I → Nd → ℝ} :
    (VoteEqM V (hold ψ M) (holdV bl bh) z v a ↔ VoteEqM V plain plain z v a) ∧
      (SlopesM V (hold ψ M) (holdV bl bh) z v a ↔ SlopesM V plain plain z v a) := by
  obtain ⟨hn, hnx, ho, hx, h1, h2, hmu, hd1, hmi⟩ := market_plain (V := V) hr a
  have hm : MovesM V (hold ψ M) (holdV bl bh) z v a = MovesM V plain plain z v a := by
    funext n y'; unfold MovesM; rw [hx, hn]
  have hd2 : dInvM V (hold ψ M) (holdV bl bh) z v a = dInvM V plain plain z v a := by
    funext n j; unfold dInvM; rw [hmu, hx, hmi]
  refine ⟨?_, by
    constructor <;> rintro ⟨s1, s2, s3, s4⟩
    · rw [hx, hd1] at s1 s2
      rw [hx, hd2] at s3 s4
      exact ⟨s1, s2, s3, s4⟩
    · rw [← hx, ← hd1] at s1 s2
      rw [← hx, ← hd2] at s3 s4
      exact ⟨s1, s2, s3, s4⟩⟩
  constructor <;> rintro ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩
  · rw [hn] at v1
    rw [ho] at v4
    rw [hm, h1] at v7
    rw [hm, h2] at v8
    exact ⟨v1, v2, fun n hi => (v3 n hi).trans (hnx n hi), v4, v5, v6, v7, v8⟩
  · rw [← hn] at v1
    rw [← ho] at v4
    rw [← hm, ← h1] at v7
    rw [← hm, ← h2] at v8
    exact ⟨v1, v2, fun n hi => (v3 n hi).trans (hnx n hi).symm, v4, v5, v6, v7, v8⟩

end Plain

/-! ## Goods, prices, and every finite tree -/

section Final

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- What people build at a node. -/
noncomputable def builtN {Nd : Type*} (V : VTree Nd I κ J) (z : Plan Nd) (n : Nd) : ℝ :=
  z n 0 - (1 - V.P.δ) * kN V plain z n

/-- **The price of a claim on one unit of capital.** -/
noncomputable def price {Nd : Type*} (z : Plan Nd) (v : Nd → ℝ) (n : Nd) : ℝ := v n / z n 0

/-- **An equilibrium with a market for claims, in a band.** Capital and the worth of claims keep to numbers that don't see the tree. -/
structure MarketEq {Nd : Type*} [Fintype Nd] (V : VTree Nd I κ J) (m0 M v0 vt : ℝ) (z : Plan Nd) (v : Nd → ℝ) (a : I → Nd → ℝ) : Prop where
  eq : VoteEqM V plain plain z v a
  slopes : SlopesM V plain plain z v a
  capital : ∀ n, Inner V n → m0 ≤ z n 0 ∧ z n 0 ≤ M
  worth : ∀ n, Inner V n → v0 ≤ v n ∧ v n ≤ vt
  last : ∀ n, ¬ Inner V n → v n = 0
  cap_pos : ∀ n, 0 < cap V z n

/-- **The rule of the price at one node (PROVED).** It uses the law of capital there, and nothing else. -/
theorem price_at {Nd : Type*} {V : VTree Nd I κ J} {z : Plan Nd} {v : Nd → ℝ} {n : Nd} (hz : 0 < z n 0) (hw : 0 < v n)
    (hc : z n 0 = nextK V plain plain z v n) :
    0 ≤ builtN V z n ∧ 0 < price z v n ∧ (V.kap n ≠ 0 → price z v n ≤ 1 ∧ (price z v n < 1 → builtN V z n = 0)) ∧
      (V.kap n = 0 → builtN V z n = 0) := by
  unfold nextK restN at hc
  unfold builtN price
  by_cases h0 : V.kap n = 0
  · rw [ite_eq_left h0] at hc
    exact ⟨by linarith, div_pos hw hz, fun h => absurd h0 h, fun _ => by linarith⟩
  · rw [ite_eq_right h0] at hc
    have h1 : v n ≤ z n 0 := by rw [hc]; exact le_max_left _ _
    have h2 : (1 - V.P.δ) * kN V plain z n ≤ z n 0 := by rw [hc]; exact le_max_right _ _
    refine ⟨by linarith, div_pos hw hz, fun _ => ⟨(div_le_one hz).mpr h1, fun h3 => ?_⟩, fun h => absurd h h0⟩
    rw [div_lt_one hz] at h3
    rcases max_choice (plain n (v n)) ((1 - V.P.δ) * kN V plain z n) with h4 | h4
    · rw [h4] at hc; exact absurd h3 (by rw [hc]; exact lt_irrefl _)
    · rw [h4] at hc; linarith

/-- **The rule of the price (PROVED).** Capital is never eaten. Where financing is open a claim costs at most one, and less than one only where nothing is
built. Where it is shut nothing is built, and the price is above zero. -/
theorem price_rule {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {m0 M v0 vt : ℝ} {z : Plan Nd} {v : Nd → ℝ} {a : I → Nd → ℝ}
    (hm : 0 < m0) (hv0 : 0 < v0) (hE : MarketEq V m0 M v0 vt z v a) {n : Nd} (hn : Inner V n) :
    0 ≤ builtN V z n ∧ 0 < price z v n ∧ (V.kap n ≠ 0 → price z v n ≤ 1 ∧ (price z v n < 1 → builtN V z n = 0)) ∧
      (V.kap n = 0 → builtN V z n = 0) :=
  price_at (hm.trans_le (hE.capital n hn).1) (hv0.trans_le (hE.worth n hn).1) (hE.eq.capital n hn)

/-- **Where output goes at one node (PROVED).** It uses that claims add up, and the law of capital. `ut` is any utility, since none is read. -/
theorem goods_at {Nd : Type*} {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ} (h : VHypT V lbar M ch ψ)
    {z : Plan Nd} {v : Nd → ℝ} {a : I → Nd → ℝ} (ut : I → ℝ → ℝ) (hcl : ∀ n, v n = ∑ j, a j n) (n : Nd) (hvp : vIn V plain v n ≠ 0)
    (hK : 0 < kN V plain z n) (hC : 0 < cap V z n) (hin : Inner V n → z n 0 = nextK V plain plain z v n) (hlast : ¬ Inner V n → v n = 0) :
    ∑ j, cN (frameM V ut) (numsM V plain plain z v).1 (numsM V plain plain z v).2 j (a j) n
      + (open Classical in if Inner V n then builtN V z n else 0) + iN V plain z n + V.lam n * yN V plain z n
      + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) + ∑ j, V.work j (cap V z n) (kN V plain z n) = yN V plain z n := by
  have hvI : cameIn V v n = vIn V plain v n := rfl
  have hsum : ∑ j, ain (frameM V ut) j (a j) n = cameIn V v n := by
    unfold cameIn
    show ∑ j, (match V.tr.par n with
        | none => V.x0 j * V.P.K0
        | some i => a j i) = _
    rcases V.tr.par n with _ | i
    · show ∑ j, V.x0 j * V.P.K0 = V.P.K0
      rw [← sum_mul, h.x0_sum, one_mul]
    · exact (hcl i).symm
  have h1 : ∑ j, cN (frameM V ut) (numsM V plain plain z v).1 (numsM V plain plain z v).2 j (a j) n
      = payN V plain plain z v n + wgN V plain z n - v n := by
    unfold cN
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum, hcl n]
    show payN V plain plain z v n / vIn V plain v n * cameIn V v n + ∑ j, V.lab j n * wgN V plain z n - _ = _
    rw [← sum_mul, V.keep.lab_sum h.ℓ_sum n, one_mul, hvI, div_mul_cancel₀ _ hvp]
  have h2 : oldN V plain plain z v n - v n = -(open Classical in if Inner V n then builtN V z n else 0) := by
    unfold oldN
    by_cases hn : Inner V n
    · simp only [ite_eq_left hn]
      have hc := hin hn
      unfold nextK at hc
      unfold builtN
      by_cases h0 : V.kap n = 0
      · rw [ite_eq_left h0] at hc ⊢; rw [hc]; unfold restN plain; ring
      · rw [ite_eq_right h0] at hc ⊢
        have := min_add_max (plain n (v n)) (restN V plain z n)
        rw [hc]
        unfold plain restN at this ⊢
        linarith
    · simp only [ite_eq_right hn]; rw [hlast hn]; ring
  have h3 := h.mreg.rn_eq hC hK
  have h4 := h.work_sum _ _ hC hK
  rw [h1, h4]
  unfold payN wgN rnN yN at *
  rw [h3]
  linarith

/-- **Where output goes (PROVED).** At every node all output is eaten, built into capital or compute, paid as levy or as compute's running cost, or
is the households' own cost of work. Trade in old claims uses none. -/
theorem goods_balance {Nd : Type*} [Fintype Nd] {V : VTree Nd I κ J} {lbar M ch : ℝ} {ψ : Nd → ℝ} (h : VHypT V lbar M ch ψ)
    {m0 v0 vt : ℝ} {z : Plan Nd} {v : Nd → ℝ} {a : I → Nd → ℝ} (hv0 : 0 < v0) (hE : MarketEq V m0 M v0 vt z v a) (n : Nd)
    (hm : 0 < m0) :
    ∑ j, cN (frameM V fun j => crraUtility (V.σ j)) (numsM V plain plain z v).1 (numsM V plain plain z v).2 j (a j) n
      + (open Classical in if Inner V n then builtN V z n else 0) + iN V plain z n + V.lam n * yN V plain z n
      + V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) + ∑ j, V.work j (cap V z n) (kN V plain z n) = yN V plain z n := by
  refine goods_at h _ hE.eq.clear n ?_ ?_ (hE.cap_pos n) (hE.eq.capital n) (hE.last n)
  · unfold vIn
    rcases hp : V.tr.par n with _ | i
    · exact h.reg.K0_pos.ne'
    · exact (hv0.trans_le (hE.worth i ⟨n, hp⟩).1).ne'
  · unfold kN
    rcases hp : V.tr.par n with _ | i
    · exact h.reg.K0_pos
    · exact hm.trans_le (hE.capital i ⟨n, hp⟩).1

universe w

/-- **Numbers that serve every finite tree.** One band `[m0, M]` for capital, one band `[v0, vt]` for what all claims are worth, a floor `c` and a top `ch` for compute.
On every finite tree that keeps the limits there is an equilibrium with a market for claims inside them. -/
def MarketBands (D : VData I κ J) (lbar lq : ℝ) (k : ℕ) (m0 M v0 vt c ch : ℝ) : Prop :=
  0 < m0 ∧ m0 ≤ D.P.K0 ∧ D.P.K0 ≤ M ∧ 0 < v0 ∧ v0 ≤ vt ∧ 0 < c ∧ c ≤ capTot D.P ∧
    ∀ (Nd : Type w) [Fintype Nd] [DecidableEq Nd] (V : VTree Nd I κ J), V.toVData = D → lq ≤ V.lq →
      V.cl = (fun _ => c) → TreeOK V.tr V.lam V.kap V.pr lbar k →
      VHypT V lbar M ch (fun _ => m0) ∧ ∃ z v a, MarketEq V m0 M v0 vt z v a ∧ z ∈ ZBox V (max vt M) ch

/-- **A market for claims on every finite tree, from primitives (PROVED).** Technology, patience, labour, the levy's bound, a least part `lq` of labour and a
bound `k` on closures in a row give one band for capital and one for what claims are worth (`MarketBands`). They serve every finite tree, whatever its length, chances,
levies and closures. On each there is an equilibrium in which capital is never eaten, claims are traded at every node, and people vote on the split and on compute.
A household without work has to meet `β (1-δ)^(1-σ) < 1`, as in the core with no last date. It rules out very patient owners. The proof uses it to bound what an owner eats. It is
not shown to be needed here. -/
theorem claims_on_every_tree [Nonempty I] {D : VData I κ J} {lbar lq : ℝ} (b : VoteBase D lbar) (hlq : 0 < lq)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (k : ℕ) :
    ∃ m0 M v0 vt c ch, MarketBands.{w} D lbar lq k m0 M v0 vt c ch := by
  have hd : 0 < 1 - D.P.δ := by linarith [b.δ_lt_one]
  have hs := pow_pos hd k
  have hd1 : 1 - D.P.δ ≤ 1 := by linarith [b.δ_pos]
  have hs1 : (1 - D.P.δ) ^ k ≤ 1 := pow_le_one₀ hd.le hd1
  have hK0 := b.reg.K0_pos
  have hD0 := b.mreg.D_pos hK0
  have hct := capTot_pos b.reg
  obtain ⟨q0, h1, h2, hq⟩ := CompleteLoopVoteTreeChain.floor_share b.mreg b.dc_nonneg b.dc_lt_one b.bc_pos
  set q := min q0 (capTot D.P / D.prod.D D.P.K0) with hqd
  have hq0 : 0 < q := lt_min h1 (div_pos hct hD0)
  have hq1 : q ≤ 1 := (min_le_left _ _).trans h2
  obtain ⟨m, M, y1, fl, v0, G, e⟩ := edges_exist b.toBase hlq hq0 k
  set m0 := m * (1 - D.P.δ) ^ k with hm0
  have hm : 0 < m0 := mul_pos e.m_pos hs
  have hmK : m0 ≤ D.P.K0 := (mul_le_of_le_one_right e.m_pos.le hs1).trans e.m_le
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
  refine ⟨m0, M, v0, G (k + 1), c, max (capTot D.P) (D.prod.D M), hm, hmK, e.K0_le, e.v0_pos, e.v0_m.trans (e.G_ge _), hc0, hcT,
    fun Nd _ _ V hV hlV hcl t => ?_⟩
  subst hV
  have h : VHypT V lbar M (max (capTot V.P) (V.prod.D M)) (fun _ => m0) :=
    hyp_of_base b t hcl hm hmK e.K0_le hc0 hcT (le_max_left _ _) (le_max_right _ _) hcD hrent
  refine ⟨h, ?_⟩
  have B := band_ok (V := V) e
  obtain ⟨MM, w, a, hw, hv, hsl⟩ := heldM_exists h B
  have hz := zH_maps h B hw
  have hcap : ∀ n, q * V.prod.D ((1 - V.P.δ) ^ k * m) ≤ cap V (zH V (fun _ => m0) M (fun _ => v0) (topV V M G k) w) n := fun n => by
    rw [mul_comm _ m]
    refine le_trans ?_ (cap_mem h hz n).1
    unfold cFl
    rcases V.tr.par n with _ | i
    · exact hcT
    · exact (congrFun hcl i).ge
  have hr := claims_range b.toBase hq0 hq1 e hlV h t.rows t.pr_sum hj hz hcap hv
  have hr' : ∀ n, Inner V n → (v0 ≤ vP w n ∧ vP w n ≤ topV V M G k n) ∧ m0 ≤ zH V (fun _ => m0) M (fun _ => v0) (topV V M G k) w n 0 ∧
      zH V (fun _ => m0) M (fun _ => v0) (topV V M G k) w n 0 ≤ M := fun n hn =>
    ⟨(hr n hn).1, (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le hd1 (t.rows n)) e.m_pos.le).trans (hr n hn).2.1, (hr n hn).2.2⟩
  have hiff := market_hold_iff (V := V) (ψ := fun _ => m0) (bl := fun _ => v0) hr' (a := a)
  exact ⟨_, _, a,
    { eq := hiff.1.mp hv
      slopes := hiff.2.mp hsl
      capital := fun n hn => (hr' n hn).2
      worth := fun n hn => ⟨(hr n hn).1.1, (hr n hn).1.2.trans (B.hi_le n)⟩
      last := fun n hn => last_zero h hv hn
      cap_pos := fun n => cap_pos h hz n }, hz⟩

end Final

end CoreClaimsBand

#print axioms CoreClaimsBand.eats_fl
#print axioms CoreClaimsBand.claims_range
#print axioms CoreClaimsBand.last_zero
#print axioms CoreClaimsBand.price_rule
#print axioms CoreClaimsBand.goods_balance
#print axioms CoreClaimsBand.claims_on_every_tree
