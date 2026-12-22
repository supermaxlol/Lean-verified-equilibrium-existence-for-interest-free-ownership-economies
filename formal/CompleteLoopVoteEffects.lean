/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteExistence

/-!
# What the votes do

These results hold on every vote equilibrium, not only on the one that
`vote_equilibrium_exists` gives.

- `split_bottom`, `split_top` (**PROVED**): the split goes as far
  towards wages as the menu allows when those whose claim share exceeds
  their labour share are decisive, and as far towards capital income
  when the others are.
- `owners_keep_scarce` (**PROVED**): when households that live from
  claims alone are decisive, investment never brings capacity up to next
  date's demand. They would lose the rent. The compute rent stays
  positive.
- `workers_build_full` (**PROVED**): when households whose gain in wages
  outweighs their loss of rent are decisive, all useful investment is
  made.
- `levy_moves_to_capital` (**PROVED**): with one working household, the
  most patient, votes by claim share move the levy to capital income in
  finite time and keep it there. The outcome of the vote changes along
  the path, unlike in the issuance model of Stages 882 and 891, where a
  share-weighted vote never changes its rule.
-/

namespace CompleteLoopVoteEffects

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopSavingWorkers CompleteLoopVoteShares
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopWorkers
  CompleteLoopVoteEconomy CompleteLoopVoteBallot

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

omit [DecidableEq I] in
/-- The marginal product of capacity, from demand: `γ B C^{γ-1} = u (D/C)^{1-γ}`. -/
theorem marginal_eq {P : CanonicalPrimitives I κ J} (hP : Regular P) {K C : ℝ} (hK : 0 < K)
    (hC : 0 < C) : P.γ * (bse P K * C ^ (P.γ - 1)) = uc P * (computeAt P K / C) ^ (1 - P.γ) := by
  have h1 : computeAt P K ^ (1 - P.γ) = P.γ * bse P K / uc P :=
    FirmOptimalComputeDemand.cstar_pow _ _ _ _ _ _ hP.A_pos hK hP.Lbar_pos hP.γ_pos hP.γ_lt_one
      hP.unitCost_pos
  have hu : uc P ≠ 0 := (show 0 < uc P from hP.unitCost_pos).ne'
  have hCp := (Real.rpow_pos_of_pos hC (1 - P.γ)).ne'
  rw [Real.div_rpow (computeAt_pos hP hK).le hC.le, h1,
    show P.γ - 1 = -(1 - P.γ) by ring, Real.rpow_neg hC.le]
  field_simp

section Props

variable [DecidableEq J] [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
  (h : VHyp E alo ahi blo bhi) {z : Path} (hz : IsVoteEq E alo ahi z)
include h hz

/-- **The levy goes to capital income (PROVED).** -/
theorem split_top (t : ℕ) (hlm : 0 < E.lam t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xV E z t)) E.rule.quota S)
    (hg : ∀ j ∈ S, xV E z t j < E.ℓ j) : z t 1 = E.thi := by
  by_contra hne
  have hτ := (hz.box t).2.1
  have hlt : z t 1 < E.thi := lt_of_le_of_ne hτ.2 hne
  refine hz.split_unbeaten t E.thi ⟨h.tlo_le, le_rfl⟩ ⟨S, hS, fun j hj => ?_⟩
  have h1 := payT_sub (E := E) (z := z) t (z t 1) E.thi j
  have h2 : 0 < (E.thi - z t 1) * (E.lam t * YV E z t * dT E z t j) :=
    mul_pos (by linarith) (mul_pos (mul_pos hlm (YV_pos h hz.toConsistent t))
      (sub_pos.mpr (hg j hj)))
  linarith

/-- **The levy goes to wages (PROVED).** -/
theorem split_bottom (t : ℕ) (hlm : 0 < E.lam t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xV E z t)) E.rule.quota S)
    (hg : ∀ j ∈ S, E.ℓ j < xV E z t j) : z t 1 = E.tlo := by
  by_contra hne
  have hτ := (hz.box t).2.1
  have hlt : E.tlo < z t 1 := lt_of_le_of_ne hτ.1 (Ne.symm hne)
  refine hz.split_unbeaten t E.tlo ⟨le_rfl, h.tlo_le⟩ ⟨S, hS, fun j hj => ?_⟩
  have h1 := payT_sub (E := E) (z := z) t (z t 1) E.tlo j
  have h2 : 0 < (z t 1 - E.tlo) * (E.lam t * YV E z t * -dT E z t j) :=
    mul_pos (by linarith) (mul_pos (mul_pos hlm (YV_pos h hz.toConsistent t))
      (by unfold dT; linarith [hg j hj]))
  linarith

omit [DecidableEq J] [Nonempty I] h hz in
/-- Income at the next date below demand. -/
theorem incNext_eq (hP : Regular E.P) (t : ℕ) {θ : ℝ} (hK : 0 < KV E z (t + 1))
    (hC : 0 < capNext E z t θ) (hD : capNext E z t θ ≤ computeAt E.P (KV E z (t + 1))) (j : I) :
    incNext E z t θ j
      = (xV E z (t + 1) j * (E.P.α - z (t + 1) 1 * E.lam (t + 1) + E.P.γ)
          + E.ℓ j * (1 - E.P.α - E.P.γ - (1 - z (t + 1) 1) * E.lam (t + 1)))
          * (bse E.P (KV E z (t + 1)) * capNext E z t θ ^ E.P.γ)
        - xV E z (t + 1) j * (uc E.P * capNext E z t θ + IV E z (t + 1)) := by
  unfold incNext rentC
  rw [min_eq_right hD, outC_binding hP hC hK hD]
  ring

/-- **Owners keep compute scarce (PROVED).** -/
theorem owners_keep_scarce (t : ℕ) (hJ : 0 < useful E z t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xV E z t)) E.rule.quota S)
    (hg : ∀ j ∈ S, E.ℓ j = 0) :
    CV E z (t + 1) < computeAt E.P (KV E z (t + 1)) ∧ 0 < rnV E z (t + 1) := by
  have hc := hz.toConsistent
  have hP := h.reg
  have hK := KV_pos h hc (t + 1)
  have hCz := CV_pos h hc (t + 1)
  suffices hlt : CV E z (t + 1) < computeAt E.P (KV E z (t + 1)) from
    ⟨hlt, (rentC_pos_iff hP h.αγ hCz hK).mpr hlt⟩
  by_contra hge
  push Not at hge
  have hθ := (hc.box t).2.2.1
  have hcap := capNext_path hc.invest t
  have hle := useful_cap h t hJ hθ.2
  change capNext E z t (z t 2) ≤ _ at hle
  have hCD : capNext E z t (z t 2) = computeAt E.P (KV E z (t + 1)) :=
    le_antisymm hle (hcap ▸ hge)
  have hb := h.bc_pos
  have hD := computeAt_pos hP hK
  -- capacity left over is below demand, so the voted share is positive
  have hgap : (1 - E.dc) * CV E z t < computeAt E.P (KV E z (t + 1)) := by
    by_contra h1
    push Not at h1
    have h2 : useful E z t ≤ E.bc * max 0 (computeAt E.P (KV E z (t + 1)) - (1 - E.dc) * CV E z t) :=
      min_le_right _ _
    rw [max_eq_left (by linarith)] at h2
    linarith
  have hθ0 : 0 < z t 2 := by
    rcases hθ.1.eq_or_lt with h0 | h0
    · exfalso
      rw [← h0] at hCD
      unfold capNext at hCD
      simp at hCD
      linarith
    · exact h0
  have hu : 0 < uc E.P := hP.unitCost_pos
  set A := E.P.α - z (t + 1) 1 * E.lam (t + 1) with hA
  have hA0 : 0 < A := cap_net_pos h (t + 1) (hc.box (t + 1)).2.1
  have hA1 : A + E.P.γ < 1 := by
    have : 0 ≤ z (t + 1) 1 * E.lam (t + 1) :=
      mul_nonneg (le_trans h.tlo_nonneg (hc.box (t + 1)).2.1.1) (h.lam_nonneg _)
    linarith [h.αγ]
  -- the marginal product near demand is close to unit cost
  have hcont : ContinuousAt (fun θ => (A + E.P.γ)
      * (E.P.γ * (bse E.P (KV E z (t + 1)) * capNext E z t θ ^ (E.P.γ - 1)))) (z t 2) := by
    have h1 : Continuous fun θ => capNext E z t θ := by unfold capNext; fun_prop
    exact continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul
      (h1.continuousAt.rpow_const (Or.inl (by rw [hCD]; exact hD.ne')))))
  have hval : (A + E.P.γ) * (E.P.γ * (bse E.P (KV E z (t + 1))
      * capNext E z t (z t 2) ^ (E.P.γ - 1))) < uc E.P := by
    rw [marginal_eq hP hK (by rw [hCD]; exact hD), hCD, div_self hD.ne', Real.one_rpow, mul_one]
    nlinarith
  have hev := (hcont.eventually_lt continuousAt_const hval).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio (z t 2)))
  have hev2 : ∀ᶠ θ in 𝓝[<] (z t 2), 0 < θ :=
    (lt_mem_nhds hθ0).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hθ3⟩ := (hev.and hev2).and self_mem_nhdsWithin |>.exists
  have hθ3 : θ < z t 2 := hθ3
  have hC' := capNext_pos h hc t hθ2.le
  have hdC : capNext E z t (z t 2) - capNext E z t θ = (z t 2 - θ) * useful E z t / E.bc := by
    unfold capNext; ring
  have hdCp : 0 < capNext E z t (z t 2) - capNext E z t θ := by
    rw [hdC]; exact div_pos (mul_pos (by linarith) hJ) hb
  refine hz.invest_unbeaten t θ ⟨hθ2.le, by linarith [hθ.2]⟩ ⟨S, hS, fun j hj => ?_⟩
  have hℓ := hg j hj
  have hx : 0 ≤ xV E z t j := shares_nonneg h hc j t
  have hx' : 0 < xV E z (t + 1) j := by
    unfold xV claimShare
    rw [hℓ]
    simp only [zero_mul, sub_zero]
    exact div_pos (sh_pos (ahyp h hc.box) j _) (yT_pos (ahyp h hc.box) _)
  have hR := RV_pos h hc (t + 1)
  have i1 := incNext_eq (E := E) (z := z) hP t hK hC' (by linarith) j
  have i2 := incNext_eq (E := E) (z := z) hP t hK (by rw [hCD]; exact hD) hle j
  rw [hℓ, zero_mul, add_zero] at i1 i2
  have ht := rpow_tangent hP.γ_pos hP.γ_lt_one hC' (by rw [hCD]; exact hD :
    0 < capNext E z t (z t 2))
  have hbse := bse_pos hP hK
  set c1 := capNext E z t θ
  set c2 := capNext E z t (z t 2)
  have hY : bse E.P (KV E z (t + 1)) * c2 ^ E.P.γ - bse E.P (KV E z (t + 1)) * c1 ^ E.P.γ
      ≤ E.P.γ * (bse E.P (KV E z (t + 1)) * c1 ^ (E.P.γ - 1)) * (c2 - c1) := by
    have := mul_le_mul_of_nonneg_left ht hbse.le
    linarith
  have hgain : 0 < incNext E z t θ j - incNext E z t (z t 2) j := by
    rw [i1, i2]
    have h1 := mul_le_mul_of_nonneg_left hY (show 0 ≤ A + E.P.γ by linarith [hP.γ_pos])
    have h2 := mul_lt_mul_of_pos_right hθ1 hdCp
    have h3 : 0 < uc E.P * (c2 - c1)
      - (A + E.P.γ) * (bse E.P (KV E z (t + 1)) * c2 ^ E.P.γ
        - bse E.P (KV E z (t + 1)) * c1 ^ E.P.γ) := by linarith
    have h4 := mul_pos hx' h3
    linarith
  unfold payI
  rw [sub_self, zero_div, hc.invest t]
  have h5 := div_pos hgain hR
  have h6 : 0 ≤ xV E z t j * ((z t 2 - θ) * useful E z t) :=
    mul_nonneg hx (mul_nonneg (by linarith) hJ.le)
  linarith

/-- **Workers build all that is useful (PROVED).** -/
theorem workers_build_full (t : ℕ) (hJ : 0 < useful E z t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xV E z t)) E.rule.quota S)
    (hg : ∀ j ∈ S, xV E z t j * (E.bc * RV E z (t + 1))
      < uc E.P * (E.ℓ j * (1 - E.P.α - E.P.γ - (1 - z (t + 1) 1) * E.lam (t + 1))
        - xV E z (t + 1) j * (1 - E.P.α - E.P.γ + z (t + 1) 1 * E.lam (t + 1)))) :
    z t 2 = 1 := by
  by_contra hne
  have hc := hz.toConsistent
  have hP := h.reg
  have hθ := (hc.box t).2.2.1
  have hlt : z t 2 < 1 := lt_of_le_of_ne hθ.2 hne
  have hK := KV_pos h hc (t + 1)
  have hb := h.bc_pos
  have hC1 := capNext_pos h hc t (zero_le_one)
  have hC2 := capNext_pos h hc t hθ.1
  have hD1 := useful_cap h t hJ (le_refl (1 : ℝ))
  have hD2 := useful_cap h t hJ hθ.2
  change capNext E z t 1 ≤ _ at hD1
  change capNext E z t (z t 2) ≤ _ at hD2
  have hR := RV_pos h hc (t + 1)
  have hu : 0 < uc E.P := hP.unitCost_pos
  have hbse := bse_pos hP hK
  have hdC : capNext E z t 1 - capNext E z t (z t 2) = (1 - z t 2) * useful E z t / E.bc := by
    unfold capNext; ring
  have hdCp : 0 < capNext E z t 1 - capNext E z t (z t 2) := by
    rw [hdC]; exact div_pos (mul_pos (by linarith) hJ) hb
  refine hz.invest_unbeaten t 1 ⟨zero_le_one, le_rfl⟩ ⟨S, hS, fun j hj => ?_⟩
  have hx : 0 ≤ xV E z t j := shares_nonneg h hc j t
  have hx' : 0 ≤ xV E z (t + 1) j := shares_nonneg h hc j (t + 1)
  have i1 := incNext_eq (E := E) (z := z) hP t hK hC1 hD1 j
  have i2 := incNext_eq (E := E) (z := z) hP t hK hC2 hD2 j
  have ht := rpow_tangent hP.γ_pos hP.γ_lt_one hC1 hC2
  have hm : uc E.P ≤ E.P.γ * (bse E.P (KV E z (t + 1)) * capNext E z t 1 ^ (E.P.γ - 1)) := by
    rw [marginal_eq hP hK hC1]
    have : (1 : ℝ) ≤ (computeAt E.P (KV E z (t + 1)) / capNext E z t 1) ^ (1 - E.P.γ) :=
      Real.one_le_rpow ((one_le_div hC1).mpr hD1) (by linarith [hP.γ_lt_one])
    nlinarith
  have hA0 := cap_net_pos h (t + 1) (hc.box (t + 1)).2.1
  have hW0 := wage_net_pos h (t + 1) (hc.box (t + 1)).2.1
  have hgj := hg j hj
  set A := E.P.α - z (t + 1) 1 * E.lam (t + 1) with hA
  set W := 1 - E.P.α - E.P.γ - (1 - z (t + 1) 1) * E.lam (t + 1)
  set c1 := capNext E z t 1
  set c2 := capNext E z t (z t 2)
  set B := bse E.P (KV E z (t + 1))
  have hY : uc E.P * (c1 - c2) ≤ B * c1 ^ E.P.γ - B * c2 ^ E.P.γ := by
    have h1 := mul_le_mul_of_nonneg_left ht hbse.le
    have h2 := mul_le_mul_of_nonneg_right hm hdCp.le
    linarith
  have hcoef : 0 ≤ xV E z (t + 1) j * (A + E.P.γ) + E.ℓ j * W :=
    add_nonneg (mul_nonneg hx' (by linarith [hP.γ_pos])) (mul_nonneg (h.ℓ_nonneg j) hW0.le)
  have hinc : xV E z t j * (E.bc * RV E z (t + 1)) * (c1 - c2)
      < incNext E z t 1 j - incNext E z t (z t 2) j := by
    rw [i1, i2]
    have h1 := mul_le_mul_of_nonneg_left hY hcoef
    have h2 := mul_lt_mul_of_pos_right hgj hdCp
    have h3 : uc E.P * (E.ℓ j * W - xV E z (t + 1) j
        * (1 - E.P.α - E.P.γ + z (t + 1) 1 * E.lam (t + 1))) * (c1 - c2)
        = (xV E z (t + 1) j * (A + E.P.γ) + E.ℓ j * W) * (uc E.P * (c1 - c2))
          - xV E z (t + 1) j * (uc E.P * (c1 - c2)) := by rw [hA]; ring
    rw [h3] at h2
    linarith
  have hdiv := div_lt_div_of_pos_right hinc hR
  have e : xV E z t j * (E.bc * RV E z (t + 1)) * (c1 - c2) / RV E z (t + 1)
      = xV E z t j * ((1 - z t 2) * useful E z t) := by
    rw [hdC]; field_simp
  rw [e] at hdiv
  unfold payI
  rw [sub_self, zero_div, hc.invest t]
  linarith

omit [Nonempty I] h in
/-- When all useful investment is made and the rent can pay for it,
capacity meets next date's demand and the rent there is zero. -/
theorem full_meets_demand [Nonempty I] (h : VHyp E alo ahi blo bhi) (t : ℕ) (hfull : z t 2 = 1)
    (hgap : (1 - E.dc) * CV E z t ≤ computeAt E.P (KV E z (t + 1)))
    (hpay : E.bc * (computeAt E.P (KV E z (t + 1)) - (1 - E.dc) * CV E z t) ≤ rnV E z t) :
    CV E z (t + 1) = computeAt E.P (KV E z (t + 1)) ∧ rnV E z (t + 1) = 0 := by
  have hc := hz.toConsistent
  have hu : useful E z t = E.bc * (computeAt E.P (KV E z (t + 1)) - (1 - E.dc) * CV E z t) := by
    unfold useful; rw [max_eq_right (by linarith), min_eq_right hpay]
  have hC : CV E z (t + 1) = computeAt E.P (KV E z (t + 1)) := by
    rw [capacity_law, hc.invest, hfull, hu]
    field_simp [h.bc_pos.ne']
    ring
  exact ⟨hC, rentC_slack h.reg h.αγ (CV_pos h hc _) (KV_pos h hc _) hC.ge⟩

/-- **Votes by claim share move the levy to capital income (PROVED).**
One household `w` holds all labour and is strictly the most patient. Its
claims grow until it holds the majority; from then on the levy falls on
capital income as far as the menu allows. -/
theorem levy_moves_to_capital (hrule : E.rule = VotingRulesOnMenu.majorityRule) {w : I}
    (hw : E.ℓ w = 1) (hβ : ∀ k, k ≠ w → E.P.β k < E.P.β w) (hone : ∃ k, k ≠ w) (hlm : ∀ t, 0 < E.lam t) :
    ∃ T, ∀ t ≥ T, z t 1 = E.thi := by
  have hc := hz.toConsistent
  have ha := ahyp h hc.box
  have hℓ0 : ∀ k, k ≠ w → E.ℓ k = 0 := by
    intro k hk
    have h1 := h.ℓ_sum
    rw [← add_sum_erase _ _ (mem_univ w), hw] at h1
    have h2 : ∑ x ∈ univ.erase w, E.ℓ x = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun i _ => h.ℓ_nonneg i).mp h2 k (mem_erase.mpr ⟨hk, mem_univ k⟩)
  -- the other households' claim shares vanish
  have hβw := h.reg.β_pos w
  have hyl : 0 < yLo alo bhi := by
    have h1 : 0 < bhi := lt_of_lt_of_le hβw (h.β_hi w)
    have h2 : alo < 1 := lt_of_le_of_lt h.alo_le h.ahi_lt_one
    exact div_pos (mul_pos h.alo_pos (by linarith [h.bhi_lt_one]))
      (by nlinarith [h.alo_pos, h.bhi_lt_one])
  have hsh0 : ∀ k, 0 < sh0 E.P E.ℓ (aP z) k := fun k => by
    rw [← sh_zero ha]; exact sh_pos ha k 0
  have hzero : ∀ k, k ≠ w → Tendsto (fun t => xV E z t k) atTop (𝓝 0) := by
    intro k hk
    have hr : 0 ≤ E.P.β k / E.P.β w := (div_pos (h.reg.β_pos k) hβw).le
    have hr1 : E.P.β k / E.P.β w < 1 := (div_lt_one hβw).mpr (hβ k hk)
    have hg := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul
      (sh0 E.P E.ℓ (aP z) k / sh0 E.P E.ℓ (aP z) w / yLo alo bhi))
    rw [mul_zero] at hg
    refine squeeze_zero (fun t => shares_nonneg h hc k t) (fun t => ?_) hg
    have hy := (yT_bounds ha h.blo_nonneg h.β_lo h.β_hi h.bhi_lt_one t).1
    have hyp := yT_pos ha t
    have hM : sh0 E.P E.ℓ (aP z) w * E.P.β w ^ t ≤ MA E.P E.ℓ (aP z) t :=
      single_le_sum (f := fun j => sh0 E.P E.ℓ (aP z) j * E.P.β j ^ t)
        (fun j _ => (mul_pos (hsh0 j) (pow_pos (h.reg.β_pos j) t)).le) (mem_univ w)
    have hw' := mul_pos (hsh0 w) (pow_pos hβw t)
    have hnum := (mul_pos (hsh0 k) (pow_pos (h.reg.β_pos k) t)).le
    have e : xV E z t k = sh E.P E.ℓ (aP z) k t / yT E.P E.ℓ (aP z) t := by
      unfold xV claimShare; rw [hℓ0 k hk]; ring
    rw [e]
    calc sh E.P E.ℓ (aP z) k t / yT E.P E.ℓ (aP z) t
        ≤ (sh0 E.P E.ℓ (aP z) k * E.P.β k ^ t / (sh0 E.P E.ℓ (aP z) w * E.P.β w ^ t))
          / yLo alo bhi := by
          refine div_le_div₀ (div_nonneg hnum hw'.le) ?_ hyl hy
          exact div_le_div_of_nonneg_left hnum hw' hM
      _ = _ := by rw [div_pow]; field_simp
  have hsum : Tendsto (fun t => ∑ k ∈ univ.erase w, xV E z t k) atTop (𝓝 0) := by
    have := tendsto_finsetSum (univ.erase w) fun k hk => hzero k (ne_of_mem_erase hk)
    simpa using this
  obtain ⟨T, hT⟩ := (hsum.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  have h1 : ∑ k, xV E z t k = 1 := claimShare_sum ha t
  have h2 : xV E z t w + ∑ k ∈ univ.erase w, xV E z t k = 1 := by
    rw [add_sum_erase _ _ (mem_univ w), h1]
  have h3 := hT t ht
  obtain ⟨k, hk⟩ := hone
  have h4 : 0 < ∑ k ∈ univ.erase w, xV E z t k := by
    refine sum_pos (fun j hj => ?_) ⟨k, mem_erase.mpr ⟨hk, mem_univ k⟩⟩
    have e : xV E z t j = sh E.P E.ℓ (aP z) j t / yT E.P E.ℓ (aP z) t := by
      unfold xV claimShare; rw [hℓ0 j (ne_of_mem_erase hj)]; ring
    rw [e]; exact div_pos (sh_pos ha j t) (yT_pos ha t)
  refine split_top h hz t (hlm t) (S := {w}) ?_ fun j hj => ?_
  · rw [hrule]
    unfold VotingPower.Decisive VotingPower.weight VotingRulesOnMenu.majorityRule
    simp only [id, sum_singleton]
    rw [h1]; linarith
  · rw [mem_singleton.mp hj, hw]; linarith

end Props

end CompleteLoopVoteEffects

#print axioms CompleteLoopVoteEffects.marginal_eq
#print axioms CompleteLoopVoteEffects.split_top
#print axioms CompleteLoopVoteEffects.split_bottom
#print axioms CompleteLoopVoteEffects.incNext_eq
#print axioms CompleteLoopVoteEffects.owners_keep_scarce
#print axioms CompleteLoopVoteEffects.workers_build_full
#print axioms CompleteLoopVoteEffects.full_meets_demand
#print axioms CompleteLoopVoteEffects.levy_moves_to_capital
