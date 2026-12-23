/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopTreeEconomy

/-!
# Production on the event tree, with the capital range derived

Work in progress.
-/

namespace CompleteLoopTreeRange

open Finset Filter Topology
open DatedJointExistence CompleteLoopProduction CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree CompleteLoopTreeEconomy CrraGeneralSigma

/-! ## CRRA utility, flattened below a floor -/

/-- CRRA utility, constant below `d`. -/
noncomputable def flat (σ d c : ℝ) : ℝ := crraUtility σ (max c d)

section Utility

variable {σ : ℝ}

theorem crra_mono (hσ : 0 < σ) (h1 : σ ≠ 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    crraUtility σ x ≤ crraUtility σ y := by
  have hy := lt_of_lt_of_le hx hxy
  obtain ⟨h0, h⟩ := crra_supergradient_general hσ h1 hy
  have := h x hx
  nlinarith

theorem crra_cont : ContinuousOn (crraUtility σ) (Set.Ioi 0) := by
  unfold crraUtility
  exact ((continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx)).sub
    continuousOn_const).div_const _

theorem crra_deriv (h1 : σ ≠ 1) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (crraUtility σ) (x ^ (-σ)) x := by
  unfold crraUtility
  have h := ((Real.hasDerivAt_rpow_const (p := 1 - σ) (Or.inl hx.ne')).sub_const 1).div_const
    (1 - σ)
  have hne : (1 - σ) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  convert h using 1
  rw [mul_div_cancel_left₀ _ hne, show 1 - σ - 1 = -σ by ring]

theorem crra_sconc (hσ : 0 < σ) (h1 : σ ≠ 1) :
    StrictConcaveOn ℝ (Set.Ioi 0) (crraUtility σ) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) crra_cont ?_
  rw [interior_Ioi]
  intro x hx y hy hxy
  rw [(crra_deriv h1 hx).deriv, (crra_deriv h1 hy).deriv]
  exact Real.rpow_lt_rpow_of_neg hx hxy (by linarith)

theorem flat_eq {d c : ℝ} (hc : d ≤ c) : flat σ d c = crraUtility σ c := by
  unfold flat; rw [max_eq_left hc]

theorem flat_cont {d : ℝ} (hd : 0 < d) : Continuous (flat σ d) :=
  crra_cont.comp_continuous (continuous_id.max continuous_const)
    fun c => lt_of_lt_of_le hd (le_max_right c d)

theorem flat_mono (hσ : 0 < σ) (h1 : σ ≠ 1) {d : ℝ} (hd : 0 < d) : Monotone (flat σ d) :=
  fun _ _ h => crra_mono hσ h1 (lt_of_lt_of_le hd (le_max_right _ _)) (max_le_max h le_rfl)

theorem crra_le_flat (hσ : 0 < σ) (h1 : σ ≠ 1) (d : ℝ) {c : ℝ} (hc : 0 < c) :
    crraUtility σ c ≤ flat σ d c := crra_mono hσ h1 hc (le_max_left _ _)

theorem flat_sconc (hσ : 0 < σ) (h1 : σ ≠ 1) {d : ℝ} (hd : 0 < d) :
    StrictConcaveOn ℝ (Set.Ici d) (flat σ d) := by
  have h := (crra_sconc hσ h1).subset (fun _ hx => lt_of_lt_of_le hd hx) (convex_Ici d)
  refine ⟨h.1, fun x hx y hy hxy a b ha hb hab => ?_⟩
  rw [flat_eq hx, flat_eq hy, flat_eq (h.1 hx hy ha.le hb.le hab)]
  exact h.2 hx hy hxy ha hb hab

theorem flat_le (hσ : 1 < σ) {d : ℝ} (hd : 0 < d) (c : ℝ) : flat σ d c ≤ 1 / (σ - 1) := by
  have hm : 0 < max c d := lt_of_lt_of_le hd (le_max_right _ _)
  have := Real.rpow_pos_of_pos hm (1 - σ)
  unfold flat crraUtility
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- Utility falls without bound as consumption goes to zero, when curvature is above one. -/
theorem crra_bot (hσ : 1 < σ) : Tendsto (crraUtility σ) (𝓝[>] 0) atBot := by
  unfold crraUtility
  exact (tendsto_atTop_add_const_right _ (-1) (tendsto_rpow_neg_nhdsGT_zero
    (by linarith : 1 - σ < 0))).atTop_div_const_of_neg (by linarith)

/-- Loss from cutting consumption by `ε`, under flattened utility. -/
theorem flat_loss (hσ : 0 < σ) (h1 : σ ≠ 1) {d c ε : ℝ} (hc : d ≤ c) (hc0 : 0 < c)
    (h : 0 < c - ε) : flat σ d c - (c - ε) ^ (-σ) * ε ≤ flat σ d (c - ε) := by
  have h2 := (crra_supergradient_general hσ h1 h).2 c hc0
  have h3 := crra_le_flat hσ h1 d h
  rw [flat_eq hc]
  nlinarith

/-- Gain from raising consumption by `e`. -/
theorem flat_gain (hσ : 0 < σ) (h1 : σ ≠ 1) {d c e : ℝ} (hd : 0 < d) (hc : d ≤ c) (he : 0 ≤ e) :
    flat σ d c + (c + e) ^ (-σ) * e ≤ flat σ d (c + e) := by
  have hc0 := lt_of_lt_of_le hd hc
  have h2 := (crra_supergradient_general hσ h1 (show 0 < c + e by linarith)).2 c hc0
  rw [flat_eq hc, flat_eq (by linarith)]
  nlinarith

end Utility

/-! ## The first-order inequality at a node where the household could save more -/

section Euler

variable {Nd I : Type*} [DecidableEq Nd] {T : TreeEcon Nd I} {S : Nd → ℝ} {j : I} {a : Nd → ℝ}

/-- Carry `ε` more claims out of node `n`. -/
def bump (a : Nd → ℝ) (n : Nd) (ε : ℝ) : Nd → ℝ := fun m => if m = n then a m + ε else a m

theorem ain_bump (n : Nd) (ε : ℝ) (k : Nd) :
    ain T j (bump a n ε) k = ain T j a k + if T.tr.par k = some n then ε else 0 := by
  unfold ain bump
  rcases T.tr.par k with _ | m
  · simp
  · simp only [Option.some.injEq]; split_ifs <;> simp

theorem VA_bump (n : Nd) (ε : ℝ) (k : Nd) : VA T S j (bump a n ε) k
    = VA T S j a k + if T.tr.par k = some n then T.R k (Kof T S k) * ε else 0 := by
  unfold VA Vof
  rw [ain_bump]
  split_ifs <;> ring

omit [DecidableEq Nd] in
theorem par_ne (n : Nd) : T.tr.par n ≠ some n := fun h => by
  have := T.tr.rank_par n n h; omega

theorem cns_bump_self (n : Nd) (ε : ℝ) :
    cnsA T S j (bump a n ε) n = cnsA T S j a n - ε := by
  unfold cnsA
  rw [VA_bump, ite_eq_right (par_ne n)]
  simp only [bump, ite_true]; ring

theorem cns_bump_child {n k : Nd} (ε : ℝ) (hk : T.tr.par k = some n) :
    cnsA T S j (bump a n ε) k = cnsA T S j a k + T.R k (Kof T S k) * ε := by
  have hne : k ≠ n := fun h => par_ne n (h ▸ hk)
  unfold cnsA
  rw [VA_bump, ite_eq_left hk]
  simp only [bump, hne, ite_false]; ring

theorem cns_bump_other {n k : Nd} (ε : ℝ) (h1 : k ≠ n) (h2 : T.tr.par k ≠ some n) :
    cnsA T S j (bump a n ε) k = cnsA T S j a k := by
  unfold cnsA
  rw [VA_bump, ite_eq_right h2]
  simp only [bump, h1, ite_false]; ring

theorem feas_bump (hκ0 : ∀ n, 0 ≤ T.κ n) (hκ1 : ∀ n, T.κ n ≤ 1) (hdep : T.dep ≤ 1)
    (hR : ∀ k, 0 ≤ T.R k (Kof T S k)) (ha : Feasible T S j a) {n : Nd} {ε : ℝ} (hε : 0 ≤ ε)
    (hn : a n + ε ≤ capA T S j a n) : Feasible T S j (bump a n ε) := fun k => by
  have hcap : capA T S j a k ≤ capA T S j (bump a n ε) k := by
    unfold capA capOf
    have hx : ain T j a k ≤ ain T j (bump a n ε) k := by
      rw [ain_bump]; split_ifs <;> linarith
    have hV : Vof T S j k (ain T j a k) ≤ Vof T S j k (ain T j (bump a n ε) k) := by
      unfold Vof; linarith [mul_le_mul_of_nonneg_left hx (hR k)]
    refine min_le_min (add_le_add (mul_le_mul_of_nonneg_left hV (hκ0 k))
      (mul_le_mul_of_nonneg_left hx (mul_nonneg (by linarith [hκ1 k]) (by linarith)))) hV
  by_cases h : k = n
  · subst h
    have e : bump a k ε k = a k + ε := by simp [bump]
    rw [e]
    exact ⟨by linarith [(ha k).1], le_trans hn hcap⟩
  · have e : bump a n ε k = a k := by simp [bump, h]
    rw [e]
    exact ⟨(ha k).1, le_trans (ha k).2 hcap⟩

/-- **The first-order inequality (PROVED).** Under a best plan, at a node
where the household carries out less than its limit, marginal utility there
is at least the discounted expected marginal value of one more claim. This
holds for a household at zero claims too. -/
theorem euler_ge [Fintype Nd] {σ d : ℝ} (hσ : 0 < σ) (h1 : σ ≠ 1) (hd : 0 < d)
    (hu : T.u j = flat σ d) (hπ : ∀ k, 0 < T.π j k) (hκ0 : ∀ n, 0 ≤ T.κ n)
    (hκ1 : ∀ n, T.κ n ≤ 1) (hdep : T.dep ≤ 1) (hR : ∀ k, 0 ≤ T.R k (Kof T S k))
    (ha : Feasible T S j a) (hbest : ∀ b, Feasible T S j b → valA T S j b ≤ valA T S j a)
    (hc : ∀ k, d ≤ cnsA T S j a k) {n : Nd} (hlt : a n < capA T S j a n) :
    ∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * (cnsA T S j a k ^ (-σ) * T.R k (Kof T S k))
      ≤ T.π j n * cnsA T S j a n ^ (-σ) := by
  have hc0 : ∀ k, 0 < cnsA T S j a k := fun k => lt_of_lt_of_le hd (hc k)
  -- the inequality for each small step
  have key : ∀ ε, 0 < ε → ε < cnsA T S j a n → ε ≤ capA T S j a n - a n →
      ∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * ((cnsA T S j a k + T.R k (Kof T S k) * ε) ^ (-σ) * T.R k (Kof T S k))
      ≤ T.π j n * (cnsA T S j a n - ε) ^ (-σ) := by
    intro ε hε h2 h3
    have hv := hbest _ (feas_bump hκ0 hκ1 hdep hR ha hε.le (by linarith : a n + ε ≤ _))
    have hpt : ∀ k, T.π j k * T.u j (cnsA T S j a k)
        + ((if T.tr.par k = some n then
            T.π j k * ((cnsA T S j a k + T.R k (Kof T S k) * ε) ^ (-σ) * T.R k (Kof T S k)) * ε
            else 0)
          - if k = n then T.π j n * (cnsA T S j a n - ε) ^ (-σ) * ε else 0)
        ≤ T.π j k * T.u j (cnsA T S j (bump a n ε) k) := by
      intro k
      rw [hu]
      by_cases hk : k = n
      · subst hk
        rw [ite_eq_right (par_ne k), ite_eq_left rfl, cns_bump_self]
        have := mul_le_mul_of_nonneg_left
          (flat_loss hσ h1 (hc k) (hc0 k) (by linarith : 0 < cnsA T S j a k - ε)) (hπ k).le
        linarith
      · rw [ite_eq_right hk]
        by_cases hp : T.tr.par k = some n
        · rw [ite_eq_left hp, cns_bump_child ε hp]
          have := mul_le_mul_of_nonneg_left
            (flat_gain hσ h1 hd (hc k) (mul_nonneg (hR k) hε.le)) (hπ k).le
          linarith
        · rw [ite_eq_right hp, cns_bump_other ε hk hp]; linarith
    have hs := sum_le_sum fun k (_ : k ∈ univ) => hpt k
    rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq' univ n, ← sum_filter, ← sum_mul] at hs
    simp only [mem_univ, ite_true] at hs
    unfold valA at hv
    have h4 := le_trans hs hv
    refine le_of_mul_le_mul_right ?_ hε
    linarith
  -- the limit
  have hL : Tendsto (fun ε : ℝ => ∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * ((cnsA T S j a k + T.R k (Kof T S k) * ε) ^ (-σ) * T.R k (Kof T S k)))
      (𝓝[>] 0) (𝓝 (∑ k ∈ univ.filter (fun k => T.tr.par k = some n),
        T.π j k * (cnsA T S j a k ^ (-σ) * T.R k (Kof T S k)))) := by
    refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ (Tendsto.mul_const _ ?_)
    have h : Tendsto (fun ε : ℝ => cnsA T S j a k + T.R k (Kof T S k) * ε) (𝓝[>] 0)
        (𝓝 (cnsA T S j a k)) := by
      have : Continuous fun ε : ℝ => cnsA T S j a k + T.R k (Kof T S k) * ε := by fun_prop
      have := this.tendsto 0
      rw [mul_zero, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h.rpow_const (Or.inl (hc0 k).ne')
  have hRt : Tendsto (fun ε : ℝ => T.π j n * (cnsA T S j a n - ε) ^ (-σ)) (𝓝[>] 0)
      (𝓝 (T.π j n * cnsA T S j a n ^ (-σ))) := by
    refine Tendsto.const_mul _ (Tendsto.rpow_const ?_ (Or.inl (hc0 n).ne'))
    have : Continuous fun ε : ℝ => cnsA T S j a n - ε := by fun_prop
    have := this.tendsto 0
    rw [sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hL hRt ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (hc0 n)),
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hlt))] with ε h2 h3 h4
  exact key ε h2 h3 (le_of_lt h4)

/-- **Consumption growth at one child.** When every child has the same
return `R`, some child has consumption at least `(β R)^{1/σ}` times
consumption at the node. -/
theorem child_growth [Fintype Nd] {σ β R : ℝ} {p c : Nd → ℝ} {tr : CompleteLoopTree.Tree Nd}
    (hσ : 0 < σ) (hβ : 0 < β) (hR : 0 < R) (hp : ∀ n, 0 < p n) (hc : ∀ n, 0 < c n) {n : Nd}
    (hch : ∃ k, tr.par k = some n)
    (hsum : ∑ k ∈ univ.filter (fun k => tr.par k = some n), p k = p n)
    (h : ∑ k ∈ univ.filter (fun k => tr.par k = some n),
        β ^ tr.rank k * p k * (c k ^ (-σ) * R) ≤ β ^ tr.rank n * p n * c n ^ (-σ)) :
    ∃ k, tr.par k = some n ∧ (β * R) ^ (1 / σ) * c n ≤ c k := by
  by_contra hne
  push Not at hne
  have hbR : 0 < β * R := mul_pos hβ hR
  have h2 : ∀ k ∈ univ.filter (fun k => tr.par k = some n),
      β ^ tr.rank n * p k * c n ^ (-σ) < β ^ tr.rank k * p k * (c k ^ (-σ) * R) := by
    intro k hk
    have hk' := (mem_filter.mp hk).2
    have h3 := Real.rpow_lt_rpow_of_neg (hc k) (hne k hk') (by linarith : -σ < 0)
    rw [Real.mul_rpow (Real.rpow_nonneg hbR.le _) (hc n).le, ← Real.rpow_mul hbR.le,
      show 1 / σ * -σ = -1 by field_simp, Real.rpow_neg_one] at h3
    have h4 : c n ^ (-σ) < β * (c k ^ (-σ) * R) := by
      rw [inv_mul_lt_iff₀ hbR] at h3; linarith
    rw [tr.rank_par k n hk', pow_succ]
    have := mul_lt_mul_of_pos_left h4 (mul_pos (pow_pos hβ (tr.rank n)) (hp k))
    linarith
  obtain ⟨k0, hk0⟩ := hch
  have h3 := sum_lt_sum_of_nonempty ⟨k0, mem_filter.mpr ⟨mem_univ _, hk0⟩⟩ h2
  have e : ∑ k ∈ univ.filter (fun k => tr.par k = some n), β ^ tr.rank n * p k * c n ^ (-σ)
      = β ^ tr.rank n * p n * c n ^ (-σ) := by
    rw [← sum_mul, ← mul_sum, hsum]
  rw [e] at h3
  linarith

end Euler

end CompleteLoopTreeRange
