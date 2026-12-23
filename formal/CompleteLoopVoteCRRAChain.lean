/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteCRRAExistence
import CompleteLoopVoteChain

/-!
# The milestone chain with votes, CRRA households and any depreciation

- `block_eq`, `Kp_eq`, `Fj_eq5` (**PROVED**): a vote equilibrium solves the
  household side of `CompleteLoopVoteHouseholds`, with the same capital, and
  claims are the vote weights' shares of it. Budgets, optimal plans, human
  wealth and clearing claims all come from there.
- `vote_chain5_closes`, `vote_chain5_exists` (**PROVED**): an equilibrium
  exists, and at every date on it the milestone chain holds: events,
  evidence, recognition, what each household owes, financing, the compute
  market, incomes, budgets, optimal plans, ownership, governance, the
  institution, and goods balance.
- `fixed_labour_clears` (**PROVED**): with labour fixed, output is the core's
  rationed output and the compute market clears at the rent.
- `split_vote_is_utility_vote5`, `invest_vote_is_utility_vote5` (**PROVED**): a
  household prefers an option exactly when it gives more CRRA lifetime
  utility at the coming returns.
- `split_top5`, `split_bottom5` (**PROVED**): the levy goes to capital income or
  to wages, depending on whether a decisive coalition holds more labour or
  more claims.
- `owners_keep_scarce5`, `workers_build_full5`, `full_meets_demand5`
  (**PROVED**): decisive owners leave compute short and keep a rent;
  decisive workers build until it is gone, if the rent can pay.

`owners_keep_scarce5` asks that owners gain less than a unit of compute costs
once demand is met, `(α + γ) g < γ`. With labour fixed `g = γ`, and this is
`α + γ < 1`.

This is a chain of its own, not a corollary of `one_chain_milestone`: there
output depends on capital alone and capacity is fixed.
-/

namespace CompleteLoopVoteCRRAChain

open Finset Filter Topology
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure EndogenousLoopGaps
  CompleteLoopCore CompleteLoopChain CompleteLoopRationed CompleteLoopJoins CompleteLoopCRRADated
  CompleteLoopVoteEconomy CompleteLoopVoteHouseholds CompleteLoopVoteBallot
  CompleteLoopVoteEffects CompleteLoopVoteMarket CompleteLoopVoteCRRA
  CompleteLoopVoteCRRAExistence

open CompleteLoopSavingWorkers hiding Om Fj Hw
open CompleteLoopProduction hiding res

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## The household side on a consistent path -/

section Block

variable {E : CEcon I κ J} {b : Bds} (h : CHyp E b) {x : Path5} (hc : Consistent5 E b x)
include h hc

/-- **The path solves the household side (PROVED).** -/
theorem block_eq : IsBlockEq (blk E x) (uP x) := by
  have H := blk_hyp h hc.box
  refine ⟨fun t => ⟨u_pos h hc.box t, ?_⟩, hc.wealth⟩
  show x t 4 < 1
  rw [hc.wealth t]
  obtain ⟨d0, d1⟩ := den_bounds h hc.box t
  have h1 := H.a_pos t
  have h2 := H.a_lt t
  nlinarith

/-- The claims households hold add up to the capital in use. -/
theorem Kp_eq : ∀ t, Kp (blk E x) (uP x) t = x t 0
  | 0 => (hc.capital 0).symm
  | t + 1 => by
      have hx := hc.box
      have hK := (K_pos h hx t).ne'
      have hu := (u_pos h hx t).ne'
      have hf := (f_pos h hx t).ne'
      have hd := (den_bounds h hx t).1.ne'
      show BC E x t * x (t + 1) 4 * (capC E x t / x t 0 * Kp (blk E x) (uP x) t / x t 4) = _
      rw [Kp_eq t, hc.capital (t + 1)]
      show _ = sC E x t * fC E x t
      have e : capC E x t = x t 4 * fC E x t / (1 - BC E x t + BC E x t * x (t + 1) 4) := by
        have h1 : x t 4 = capC E x t / fC E x t * (1 - BC E x t + BC E x t * x (t + 1) 4) :=
          hc.wealth t
        rw [eq_div_iff hd]
        conv_rhs => rw [h1]
        field_simp
      rw [e]
      unfold sC
      field_simp

theorem RK_eq (t : ℕ) : (blk E x).R t * Kp (blk E x) (uP x) t = capC E x t := by
  rw [Kp_eq h hc]
  show capC E x t / x t 0 * x t 0 = _
  field_simp [(K_pos h hc.box t).ne']

theorem res_eq5 (t : ℕ) : res (blk E x) (uP x) t = fC E x t := by
  unfold res
  rw [RK_eq h hc]
  show capC E x t / (capC E x t / fC E x t) = _
  have h1 := (cap_pos h hc.box t).ne'
  have h2 := (f_pos h hc.box t).ne'
  field_simp

theorem wage_eq (t : ℕ) : wage (blk E x) (uP x) t = wgC E x t := by
  unfold wage
  rw [res_eq5 h hc]
  show (1 - capC E x t / fC E x t) * fC E x t = _
  have h2 := (f_pos h hc.box t).ne'
  rw [sub_mul, one_mul, div_mul_cancel₀ _ h2]
  unfold fC; ring

theorem Om_eq5 (t : ℕ) : Om (blk E x) (uP x) t = capC E x t / x t 4 := by
  unfold Om; rw [RK_eq h hc]; rfl

/-- Household `j`'s claims are its share of capital. -/
theorem Fj_eq5 (j : I) (t : ℕ) : Fj (blk E x) (uP x) j t = xC E x t j * x t 0 := by
  have hR : (blk E x).R t = capC E x t / x t 0 := rfl
  have h1 := (cap_pos h hc.box t).ne'
  have h2 := (K_pos h hc.box t).ne'
  have h3 := (u_pos h hc.box t).ne'
  unfold Fj Hw
  rw [Om_eq5 h hc, hR]
  show (th (blk E x) (x 0 4) j t * _ - E.ℓ j * ((1 - x t 4) * _)) / _ = _
  unfold xC
  field_simp

theorem wealth_eq5 (j : I) (t : ℕ) :
    th (blk E x) (uP x 0) j t * Om (blk E x) (uP x) t = wealthC E x t j := by
  rw [Om_eq5 h hc]; rfl

omit h in
/-- The capacity law. -/
theorem capacity_law5 (t : ℕ) : x (t + 1) 1 = (1 - E.dc) * x t 1 + IC E x t / E.bc :=
  hc.capacity (t + 1)

omit h in
theorem capNext_path5 (t : ℕ) : capNextC E x t (x t 3) = x (t + 1) 1 :=
  (capacity_law5 hc t).symm

/-- Claim shares add to one. -/
theorem xC_sum [Nonempty I] (t : ℕ) : ∑ j, xC E x t j = 1 := by
  have h1 := claims_clear (blk_hyp h hc.box) (block_eq h hc) t
  simp_rw [Fj_eq5 h hc] at h1
  rw [← sum_mul, Kp_eq h hc] at h1
  exact mul_right_cancel₀ (K_pos h hc.box t).ne' (by rw [h1, one_mul])

/-- At date zero claim shares are the starting shares. -/
theorem xC_zero [Nonempty I] (j : I) : xC E x 0 j = E.P.x0 j := by
  have h1 := Fj_zero (blk_hyp h hc.box) (block_eq h hc) j
  rw [Fj_eq5 h hc] at h1
  have h2 : x 0 0 = E.P.K0 := hc.capital 0
  have h3 : xC E x 0 j * x 0 0 = E.P.x0 j * E.P.K0 := h1
  rw [h2] at h3
  exact mul_right_cancel₀ h.reg.K0_pos.ne' h3

/-- At the option in force, the payoff is the household's wealth. -/
theorem payTC_path (t : ℕ) (j : I) : payTC E x t (x t 2) j = wealthC E x t j := by
  have h3 := (u_pos h hc.box t).ne'
  have e : payTC E x t (x t 2) j
      = xC E x t j * capC E x t + E.ℓ j * (wgC E x t + (capC E x t / x t 4 - fC E x t)) := by
    unfold payTC capC wgC; ring
  rw [e]
  unfold fC xC wealthC
  field_simp
  ring

omit h hc in
theorem payIC_path (t : ℕ) (j : I) : payIC E x t (x t 3) j = wealthC E x t j := by
  unfold payIC IC; simp

/-- **Goods balance (PROVED):** consumption, new capital, compute investment,
upkeep, the running cost of compute and the cost of work use up output and
undepreciated capital. With labour fixed the cost of work is zero. -/
theorem goods5 [Nonempty I] (t : ℕ) :
    (∑ j, cj (blk E x) (uP x) j t) + x (t + 1) 0 + IC E x t + E.lam t * YC E x t
      + E.prod.uc * min (E.prod.D (x t 0)) (x t 1)
      + (1 - E.prod.α - E.prod.γ - E.prod.ω) * YC E x t = YC E x t + (1 - E.P.δ) * x t 0 := by
  have h1 := goods (blk_hyp h hc.box) (block_eq h hc) t
  rw [Kp_eq h hc, res_eq5 h hc, f_eq] at h1
  have h2 : rnC E x t = E.prod.γ * YC E x t - E.prod.uc * min (E.prod.D (x t 0)) (x t 1) :=
    h.mreg.rn_eq (C_pos h hc.box t) (K_pos h hc.box t)
  rw [h2] at h1
  linarith

end Block

/-! ## A vote is a vote on lifetime utility -/

/-- The most utility household `j` can reach from total wealth `W` at date
`t`, on the coming returns of the path (`dated_crra_bellman`). -/
noncomputable def value (E : CEcon I κ J) (x : Path5) (j : I) (t : ℕ) (W : ℝ) : ℝ :=
  CRRAValueIteration.hom (E.σ j) (Acoef (E.σ j) (E.P.β j) (blk E x).R t) W

section Utility

variable {E : CEcon I κ J} {b : Bds} (h : CHyp E b) {x : Path5} (hx : x ∈ Box5 E b)
include h hx

/-- **More wealth is more utility (PROVED),** on either side of curvature one. -/
theorem value_lt_iff (j : I) (t : ℕ) {W W' : ℝ} (hW : 0 < W) (hW' : 0 < W') :
    value E x j t W < value E x j t W' ↔ W < W' := by
  have hA := Acoef_pos ((blk_hyp h hx).path j) t
  have mono : ∀ {V V' : ℝ}, 0 < V → V < V' → value E x j t V < value E x j t V' := by
    intro V V' hV hVV
    unfold value CRRAValueIteration.hom
    rcases lt_or_gt_of_ne (h.σ_ne_one j) with hs | hs
    · have h1 : 0 < 1 - E.σ j := by linarith
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hV.le hVV h1) hA) h1
    · have h1 : 1 - E.σ j < 0 := by linarith
      rw [div_lt_div_right_of_neg h1]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hV hVV h1) hA
  refine ⟨fun hlt => ?_, mono hW⟩
  by_contra hn
  rcases (not_lt.mp hn).eq_or_lt with he | hl
  · rw [he] at hlt; exact lt_irrefl _ hlt
  · exact lt_asymm hlt (mono hW' hl)

theorem payTC_pos [Nonempty I] (hc : Consistent5 E b x) (t : ℕ) (j : I) {τ : ℝ}
    (hτ : τ ∈ Set.Icc E.tlo E.thi) : 0 < payTC E x t τ j := by
  have hY := Y_pos h hx t
  have hl := h.lam_nonneg t
  have hI := (I_bounds h hx t).2.2.2
  have hδ := mul_nonneg (sub_nonneg.mpr h.reg.δ_le_one) (K_pos h hx t).le
  have h1 : 0 < (E.prod.α - τ * E.lam t) * YC E x t := mul_pos
    (by linarith [mul_le_mul_of_nonneg_right hτ.2 hl, h.cap_ok t]) hY
  have h2 : 0 < (E.prod.ω - (1 - τ) * E.lam t) * YC E x t := mul_pos
    (by nlinarith [h.wage_ok t, mul_le_mul_of_nonneg_right hτ.1 hl]) hY
  have h3 : 0 ≤ capC E x t / x t 4 - fC E x t := by
    have hr := res_eq (blk_hyp h hx) (block_eq h hc) t
    rw [res_eq5 h hc, Om_eq5 h hc] at hr
    rw [hr]
    have hO := div_pos (cap_pos h hx t) (u_pos h hx t)
    have := (den_bounds h hx t).2
    have : (1 - Bt (blk E x) (uP x 0) t + Bt (blk E x) (uP x 0) t * uP x (t + 1)) ≤ 1 := this
    nlinarith
  have hx0 := claims_nonneg h hx j t
  have hg1 : 0 < (E.prod.α - τ * E.lam t) * YC E x t + (rnC E x t - IC E x t)
    + (1 - E.P.δ) * x t 0 := by linarith
  have hg2 : 0 < (E.prod.ω - (1 - τ) * E.lam t) * YC E x t
    + (capC E x t / x t 4 - fC E x t) := by linarith
  unfold payTC
  rcases (h.ℓ_nonneg j).eq_or_lt with h0 | h0
  · have hxp : 0 < xC E x t j := by
      unfold xC
      rw [← h0, zero_mul, sub_zero]
      exact div_pos (th_pos (blk_hyp h hx) (block_eq h hc) j t) (u_pos h hx t)
    rw [← h0, zero_mul, add_zero]
    exact mul_pos hxp hg1
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hx0 hg1.le) (mul_pos h0 hg2)

/-- **The split vote is a vote on lifetime utility (PROVED).** -/
theorem split_vote_is_utility_vote5 [Nonempty I] (hc : Consistent5 E b x) (t : ℕ) (j : I)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Icc E.tlo E.thi) (hτ' : τ' ∈ Set.Icc E.tlo E.thi) :
    value E x j t (payTC E x t τ j) < value E x j t (payTC E x t τ' j)
      ↔ payTC E x t τ j < payTC E x t τ' j :=
  value_lt_iff h hx j t (payTC_pos h hx hc t j hτ) (payTC_pos h hx hc t j hτ')

/-- **So is the investment vote (PROVED).** A household prefers another
share exactly when that share leaves it positive wealth and more utility. -/
theorem invest_vote_is_utility_vote5 [Nonempty I] (hc : Consistent5 E b x) (t : ℕ) (j : I)
    (θ : ℝ) : payIC E x t (x t 3) j < payIC E x t θ j ↔ 0 < payIC E x t θ j ∧
      value E x j t (payIC E x t (x t 3) j) < value E x j t (payIC E x t θ j) := by
  have hW : 0 < payIC E x t (x t 3) j := by
    rw [payIC_path, ← wealth_eq5 h hc]
    exact Omj_pos (blk_hyp h hx) (block_eq h hc) j t
  constructor
  · intro hlt
    have h' := hW.trans hlt
    exact ⟨h', (value_lt_iff h hx j t hW h').mpr hlt⟩
  · rintro ⟨h', hlt⟩
    exact (value_lt_iff h hx j t hW h').mp hlt

end Utility

/-! ## The chain -/

/-- What household `j` owes for upkeep: its part of the voted capital share
and of the voted labour share. -/
noncomputable def owes5 (E : CEcon I κ J) (x : Path5) (j : I) (t : ℕ) : ℝ :=
  xC E x t j * x t 2 * E.lam t * YC E x t + E.ℓ j * (1 - x t 2) * E.lam t * YC E x t

/-- **One date of the milestone chain**, with votes, CRRA households and any
depreciation. -/
def VoteChain5 (E : CEcon I κ J) (u : ℝ) (x0 : InstitutionalState) (d : ℕ → Disturbance)
    (x : Path5) (t : ℕ) : Prop :=
  -- Events, Evidence, Recognition
  instPath x0 d (t + 1) = successorState (instPath x0 d t)
    (maintenanceAction (instPath x0 d t)) (d t) ∧
  KEvidence (instPath x0 d t) ∧
  ((instPath x0 d t).spec = x0.spec ∧
    InteroperableUnder (instPath x0 d t).standard (instPath x0 d t).spec
      (instPath x0 d t).financingSpec) ∧
  -- Contracts: what each household owes under the voted split, and the total
  ((∀ j, 0 ≤ owes5 E x j t) ∧ ∑ j, owes5 E x j t = E.lam t * YC E x t) ∧
  -- Financing: the two voted parts add to the upkeep the institution needs
  (x t 2 * E.lam t * YC E x t + (1 - x t 2) * E.lam t * YC E x t
    = u * YC E x t * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ)) ∧
  -- Production: compute in use is what fits capacity, it is paid its share,
  -- and the rent is positive exactly when capacity binds
  (rnC E x t = E.prod.γ * YC E x t - E.prod.uc * min (E.prod.D (x t 0)) (x t 1) ∧ 0 ≤ rnC E x t ∧
    (0 < rnC E x t ↔ x t 1 < E.prod.D (x t 0))) ∧
  -- Household income: both sides are left with something after their part
  (0 < capC E x t ∧ 0 < wgC E x t) ∧
  -- Saving: every budget holds with the levy owed taken out, and every whole
  -- plan is best, up to a tail that vanishes
  (∀ j, 0 < cj (blk E x) (uP x) j t ∧
    cj (blk E x) (uP x) j t + xC E x (t + 1) j * x (t + 1) 0
      = xC E x t j * (E.prod.α * YC E x t + (rnC E x t - IC E x t) + (1 - E.P.δ) * x t 0)
        + E.ℓ j * (E.prod.ω * YC E x t) - owes5 E x j t) ∧
  (∀ j, Tendsto (tail (blk E x) (uP x) j) atTop (𝓝 0) ∧
    ∀ T (c F : ℕ → ℝ), F 0 = E.P.x0 j * E.P.K0 → (∀ s, 0 ≤ F s) → (∀ s, s < T → 0 < c s) →
      (∀ s, s < T → c s + F (s + 1) = capC E x s / x s 0 * F s + E.ℓ j * wgC E x s) →
      CompleteLoopOneChain.utilC (E.σ j) (E.P.β j) c T
        ≤ CompleteLoopOneChain.utilC (E.σ j) (E.P.β j) (cj (blk E x) (uP x) j) T
          + tail (blk E x) (uP x) j T) ∧
  -- Ownership: claims clear and are never negative
  (∑ j, xC E x t j * x t 0 = x t 0 ∧ ∀ j, 0 ≤ xC E x t j * x t 0) ∧
  -- Governance: no split and no investment share beats the one in force
  ((∀ τ ∈ Set.Icc E.tlo E.thi, ¬ Carries E.rule (xC E x t) (payTC E x t) τ (x t 2)) ∧
    ∀ θ ∈ Set.Icc (0 : ℝ) 1, ¬ Carries E.rule (xC E x t) (payIC E x t) θ (x t 3)) ∧
  -- Governance reaches production: the voted investment, on top of what keeps
  -- the floor, is next date's capacity, and the rent pays for it
  (x (t + 1) 1 = (1 - E.dc) * x t 1
      + (baseC E x t + x t 3 * (topC E x t - baseC E x t)) / E.bc ∧
    IC E x t ≤ rnC E x t ∧ E.cl ≤ x (t + 1) 1) ∧
  -- the institution
  (InstitutionalViability (instPath x0 d t) ∧
    instPath x0 d t ∈ OWRV.RecursiveViability.Kern institutionalSys) ∧
  -- Settlement: goods balance
  ((∑ j, cj (blk E x) (uP x) j t) + x (t + 1) 0 + IC E x t + E.lam t * YC E x t
    + E.prod.uc * min (E.prod.D (x t 0)) (x t 1)
      + (1 - E.prod.α - E.prod.γ - E.prod.ω) * YC E x t = YC E x t + (1 - E.P.δ) * x t 0)

/-- **The chain closes at every date on every vote equilibrium (PROVED).** -/
theorem vote_chain5_closes [Nonempty I] {E : CEcon I κ J} {b : Bds} (h : CHyp E b) {u : ℝ}
    {x0 : InstitutionalState} {d : ℕ → Disturbance} (hlam : E.lam = lamI u x0 d)
    (hx0 : InstitutionalViability x0) {x : Path5} (hz : IsVoteEq5 E b x) (t : ℕ) :
    VoteChain5 E u x0 d x t := by
  have hc := hz.toConsistent5
  have hx := hc.box
  have H := blk_hyp h hx
  have hu := block_eq h hc
  have hK := K_pos h hx t
  have hC := C_pos h hx t
  have hviab := instPath_viable x0 hx0 d t
  have hxn : ∀ j, 0 ≤ xC E x t j := fun j => claims_nonneg h hx j t
  refine ⟨rfl, hviab.1, ⟨CompleteLoopChain.spec_instPath x0 d t, hviab.2.1.2.2.2.2.1⟩, ?_, ?_,
    ⟨h.mreg.rn_eq hC hK, h.mreg.rn_nonneg hC hK, h.mreg.rn_pos_iff hC hK⟩,
    ⟨cap_pos h hx t, wg_pos h hx t⟩,
    fun j => ⟨cj_pos H hu j t, ?_⟩, fun j => ⟨tail_tendsto H hu j, fun T c F h0 h1 h2 h3 => ?_⟩,
    ⟨by rw [← sum_mul, xC_sum h hc, one_mul], fun j => mul_nonneg (hxn j) hK.le⟩,
    ⟨hz.split_unbeaten t, hz.invest_unbeaten t⟩,
    ⟨capacity_law5 hc t, (I_bounds h hx t).2.2.2, (hx (t + 1)).2.1.1⟩,
    ⟨hviab, viable_subset_kernel hviab⟩, goods5 h hc t⟩
  · have hτ := (hx t).2.2.1
    have h0 := mul_nonneg (h.lam_nonneg t) (Y_pos h hx t).le
    have hτ0 : 0 ≤ x t 2 := h.tlo_nonneg.trans hτ.1
    have hτ1 : 0 ≤ 1 - x t 2 := by linarith [hτ.2, h.thi_le_one]
    refine ⟨fun j => add_nonneg ?_ ?_, ?_⟩
    · rw [mul_assoc]; exact mul_nonneg (mul_nonneg (hxn j) hτ0) h0
    · rw [mul_assoc]; exact mul_nonneg (mul_nonneg (h.ℓ_nonneg j) hτ1) h0
    · unfold owes5
      rw [sum_add_distrib]
      simp_rw [← sum_mul]
      rw [xC_sum h hc, h.ℓ_sum]
      ring
  · have e : E.lam t = u * ((4 * adminCost (instPath x0 d t) : ℕ) : ℝ) := by rw [hlam]; rfl
    rw [e]; ring
  · have h1 := budget H hu j t
    rw [Fj_eq5 h hc, Fj_eq5 h hc, wage_eq h hc] at h1
    rw [h1]
    have hR : (blk E x).R t = capC E x t / x t 0 := rfl
    have e : (blk E x).R t * (xC E x t j * x t 0) = xC E x t j * capC E x t := by
      rw [hR]; field_simp
    rw [e]
    show xC E x t j * capC E x t + E.ℓ j * wgC E x t = _
    unfold owes5 capC wgC
    ring
  · refine plan_optimal H hu j T c F h0 h1 h2 fun s hs => ?_
    rw [wage_eq h hc]
    exact h3 s hs

/-- **With labour fixed, the compute market clears (PROVED):** output is the
core's rationed output and the rent is the rent of the cleared market. -/
theorem fixed_labour_clears [DecidableEq J] {E : CEcon I κ J} {b : Bds} (h : CHyp E b) (hm : E.prod = fixedL E.P)
    {x : Path5} (hx : x ∈ Box5 E b) (t : ℕ) :
    ClearsAt (atCap E.P (x t 1)) (x t 0) (clearPC (atCap E.P (x t 1)) (x t 0)).1
      (clearPC (atCap E.P (x t 1)) (x t 0)).2 ∧
    YC E x t = outR (atCap E.P (x t 1)) (x t 0) ∧
    rnC E x t = rent (atCap E.P (x t 1)) (x t 0) := by
  have hK := K_pos h hx t
  have hC := C_pos h hx t
  have hαγ : E.P.α + E.P.γ < 1 := by have := αγ h; rwa [hm] at this
  refine ⟨(clearing_at (atCap_regular h.reg hC) hK).1, ?_, ?_⟩
  · unfold YC; rw [hm]; exact outC_eq h.reg _ _
  · unfold rnC; rw [hm]; exact rentC_eq h.reg hαγ hC hK

/-- **Votes, one chain (PROVED).** An equilibrium exists and the chain closes
at every date on it. -/
theorem vote_chain5_exists [Nonempty I] {E : CEcon I κ J} {b : Bds} (h : CHyp E b)
    (hw : ∀ j, Continuous fun y => E.rule.weights y j) {u : ℝ} {x0 : InstitutionalState}
    {d : ℕ → Disturbance} (hlam : E.lam = lamI u x0 d) (hx0 : InstitutionalViability x0) :
    ∃ x, IsVoteEq5 E b x ∧ ∀ t, VoteChain5 E u x0 d x t := by
  obtain ⟨x, hz⟩ := vote_equilibrium_exists h hw
  exact ⟨x, hz, vote_chain5_closes h hlam hx0 hz⟩

/-! ## What the votes do -/

section Effects

variable [Nonempty I] {E : CEcon I κ J} {b : Bds} (h : CHyp E b) {x : Path5}
  (hz : IsVoteEq5 E b x)
include h hz

omit [Nonempty I] in
/-- **The levy goes to capital income (PROVED)** when a decisive coalition
holds a larger share of labour than of claims. -/
theorem split_top5 (t : ℕ) (hlm : 0 < E.lam t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xC E x t)) E.rule.quota S)
    (hg : ∀ j ∈ S, xC E x t j < E.ℓ j) : x t 2 = E.thi := by
  by_contra hne
  have hτ := (hz.box t).2.2.1
  have hlt : x t 2 < E.thi := lt_of_le_of_ne hτ.2 hne
  refine hz.split_unbeaten t E.thi ⟨h.tlo_le, le_rfl⟩ ⟨S, hS, fun j hj => ?_⟩
  have h1 := payTC_sub E x t (x t 2) E.thi j
  have h2 : 0 < (E.thi - x t 2) * (E.lam t * YC E x t * dTC E x t j) :=
    mul_pos (by linarith) (mul_pos (mul_pos hlm (Y_pos h hz.box t)) (sub_pos.mpr (hg j hj)))
  linarith

omit [Nonempty I] in
/-- **The levy goes to wages (PROVED)** when a decisive coalition holds a
larger share of claims than of labour. -/
theorem split_bottom5 (t : ℕ) (hlm : 0 < E.lam t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xC E x t)) E.rule.quota S)
    (hg : ∀ j ∈ S, E.ℓ j < xC E x t j) : x t 2 = E.tlo := by
  by_contra hne
  have hτ := (hz.box t).2.2.1
  have hlt : E.tlo < x t 2 := lt_of_le_of_ne hτ.1 (Ne.symm hne)
  refine hz.split_unbeaten t E.tlo ⟨le_rfl, h.tlo_le⟩ ⟨S, hS, fun j hj => ?_⟩
  have h1 := payTC_sub E x t (x t 2) E.tlo j
  have h2 : 0 < (x t 2 - E.tlo) * (E.lam t * YC E x t * -dTC E x t j) :=
    mul_pos (by linarith) (mul_pos (mul_pos hlm (Y_pos h hz.box t))
      (by unfold dTC; linarith [hg j hj]))
  linarith

omit [Nonempty I] h hz in
/-- Income at the next date below demand. -/
theorem incNextC_eq (hP : MktReg E.prod) (t : ℕ) {θ : ℝ} (hK : 0 < x (t + 1) 0)
    (hC : 0 < capNextC E x t θ) (hD : capNextC E x t θ ≤ E.prod.D (x (t + 1) 0)) (j : I) :
    incNextC E x t θ j
      = (xC E x (t + 1) j * (E.prod.α - x (t + 1) 2 * E.lam (t + 1) + E.prod.γ)
          + E.ℓ j * (E.prod.ω - (1 - x (t + 1) 2) * E.lam (t + 1)))
          * (E.prod.bs (x (t + 1) 0) * capNextC E x t θ ^ E.prod.g)
        - xC E x (t + 1) j * (E.prod.uc * capNextC E x t θ + IC E x (t + 1)) := by
  unfold incNextC
  rw [hP.rn_eq hC hK, min_eq_right hD, hP.Y_binding hC hK hD]
  ring

/-- **Owners keep compute scarce (PROVED).** When there is something useful
to build and those who live on claims alone are decisive, next date's
capacity stays below demand and its rent is positive. -/
theorem owners_keep_scarce5 (t : ℕ) (hJ : 0 < topC E x t - baseC E x t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xC E x t)) E.rule.quota S)
    (hown : (E.prod.α + E.prod.γ) * E.prod.g < E.prod.γ)
    (hg : ∀ j ∈ S, E.ℓ j = 0) :
    x (t + 1) 1 < E.prod.D (x (t + 1) 0) ∧ 0 < rnC E x (t + 1) := by
  have hc := hz.toConsistent5
  have hx := hc.box
  have hP := h.mreg
  have hK := K_pos h hx (t + 1)
  have hCz := C_pos h hx (t + 1)
  suffices hlt : x (t + 1) 1 < E.prod.D (x (t + 1) 0) from
    ⟨hlt, (hP.rn_pos_iff hCz hK).mpr hlt⟩
  by_contra hge
  push Not at hge
  have hθ := (hx t).2.2.2.1
  have hcap := capNext_path5 hc t
  have hle := (capNext_dem h hx t hJ hθ).2
  have hCD : capNextC E x t (x t 3) = E.prod.D (x (t + 1) 0) :=
    le_antisymm hle (hcap ▸ hge)
  have hb := h.bc_pos
  have hD := hP.D_pos hK
  have hdCgen : ∀ θ, capNextC E x t (x t 3) - capNextC E x t θ
      = (x t 3 - θ) * (topC E x t - baseC E x t) / E.bc := fun θ => by
    unfold capNextC spend; ring
  -- keeping the floor alone leaves capacity below demand, so the voted share is positive
  have hθ0 : 0 < x t 3 := by
    rcases hθ.1.eq_or_lt with h0 | h0
    · exfalso
      have h1 := (capNext_dem h hx t hJ (θ := 1) ⟨zero_le_one, le_rfl⟩).2
      have h2 := hdCgen 1
      rw [← h0] at h2 hCD
      have h3 : (0 - 1) * (topC E x t - baseC E x t) / E.bc < 0 :=
        div_neg_of_neg_of_pos (by linarith) hb
      linarith
    · exact h0
  have hu : 0 < E.prod.uc := hP.uc_pos
  set A := E.prod.α - x (t + 1) 2 * E.lam (t + 1) with hA
  have hA0 : 0 < A := (split_pos h hx (t + 1)).1
  have hg0 : 0 < E.prod.g := hP.γ_pos.trans_le hP.γ_le_g
  have hA1 : (A + E.prod.γ) * E.prod.g < E.prod.γ := by
    have : 0 ≤ x (t + 1) 2 * E.lam (t + 1) :=
      mul_nonneg (h.tlo_nonneg.trans (hx (t + 1)).2.2.1.1) (h.lam_nonneg _)
    nlinarith [mul_nonneg this hg0.le]
  -- the marginal product near demand is close to unit cost
  have hcont : ContinuousAt (fun θ => (A + E.prod.γ)
      * (E.prod.g * (E.prod.bs (x (t + 1) 0) * capNextC E x t θ ^ (E.prod.g - 1)))) (x t 3) := by
    have h1 : Continuous fun θ => capNextC E x t θ := by unfold capNextC spend; fun_prop
    exact continuousAt_const.mul (continuousAt_const.mul (continuousAt_const.mul
      (h1.continuousAt.rpow_const (Or.inl (by rw [hCD]; exact hD.ne')))))
  have hval : (A + E.prod.γ) * (E.prod.g * (E.prod.bs (x (t + 1) 0)
      * capNextC E x t (x t 3) ^ (E.prod.g - 1))) < E.prod.uc := by
    rw [hCD]
    have h1 := hP.at_demand hK
    have h2 : 0 < E.prod.bs (x (t + 1) 0) * E.prod.D (x (t + 1) 0) ^ (E.prod.g - 1) :=
      mul_pos (hP.bs_pos hK) (Real.rpow_pos_of_pos hD _)
    rw [← h1]
    calc _ = (A + E.prod.γ) * E.prod.g
          * (E.prod.bs (x (t + 1) 0) * E.prod.D (x (t + 1) 0) ^ (E.prod.g - 1)) := by ring
      _ < _ := mul_lt_mul_of_pos_right hA1 h2
  have hev := (hcont.eventually_lt continuousAt_const hval).filter_mono
    (nhdsWithin_le_nhds (s := Set.Iio (x t 3)))
  have hev2 : ∀ᶠ θ in 𝓝[<] (x t 3), 0 < θ :=
    (lt_mem_nhds hθ0).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hθ3⟩ := (hev.and hev2).and self_mem_nhdsWithin |>.exists
  have hθ3 : θ < x t 3 := hθ3
  obtain ⟨hC', hD'⟩ := capNext_dem h hx t hJ (θ := θ) ⟨hθ2.le, by linarith [hθ.2]⟩
  have hdC := hdCgen θ
  have hdCp : 0 < capNextC E x t (x t 3) - capNextC E x t θ := by
    rw [hdC]; exact div_pos (mul_pos (by linarith) hJ) hb
  refine hz.invest_unbeaten t θ ⟨hθ2.le, by linarith [hθ.2]⟩ ⟨S, hS, fun j hj => ?_⟩
  have hℓ := hg j hj
  have hx0 : 0 ≤ xC E x t j := claims_nonneg h hx j t
  have hx' : 0 < xC E x (t + 1) j := by
    unfold xC
    rw [hℓ, zero_mul, sub_zero]
    exact div_pos (th_pos (blk_hyp h hx) (block_eq h hc) j _) (u_pos h hx _)
  have hR : 0 < (blk E x).R (t + 1) := h.Rlo_pos.trans_le (ret_mem h hx (t + 1)).1
  have i1 := incNextC_eq (E := E) (x := x) hP t hK hC' hD' j
  have i2 := incNextC_eq (E := E) (x := x) hP t hK (by rw [hCD]; exact hD) hle j
  rw [hℓ, zero_mul, add_zero] at i1 i2
  have ht := rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC' (by rw [hCD]; exact hD :
    0 < capNextC E x t (x t 3))
  have hbse := hP.bs_pos hK
  set c1 := capNextC E x t θ
  set c2 := capNextC E x t (x t 3)
  have hY : E.prod.bs (x (t + 1) 0) * c2 ^ E.prod.g - E.prod.bs (x (t + 1) 0) * c1 ^ E.prod.g
      ≤ E.prod.g * (E.prod.bs (x (t + 1) 0) * c1 ^ (E.prod.g - 1)) * (c2 - c1) := by
    have := mul_le_mul_of_nonneg_left ht hbse.le
    linarith
  have hgain : 0 < incNextC E x t θ j - incNextC E x t (x t 3) j := by
    rw [i1, i2]
    have h1 := mul_le_mul_of_nonneg_left hY (show 0 ≤ A + E.prod.γ by linarith [hP.γ_pos])
    have h2 := mul_lt_mul_of_pos_right hθ1 hdCp
    have h3 : 0 < E.prod.uc * (c2 - c1)
      - (A + E.prod.γ) * (E.prod.bs (x (t + 1) 0) * c2 ^ E.prod.g
        - E.prod.bs (x (t + 1) 0) * c1 ^ E.prod.g) := by linarith
    have h4 := mul_pos hx' h3
    linarith
  have h5 := div_pos hgain hR
  have h6 : 0 ≤ xC E x t j * ((x t 3 - θ) * (topC E x t - baseC E x t)) :=
    mul_nonneg hx0 (mul_nonneg (by linarith) hJ.le)
  have h7 : IC E x t - spend E x t θ = (x t 3 - θ) * (topC E x t - baseC E x t) := by
    unfold IC spend; ring
  have h8 : IC E x t - spend E x t (x t 3) = 0 := sub_self _
  unfold payIC
  rw [sub_self, zero_div, h7, h8]
  linarith

/-- **Workers build all that is useful (PROVED)** when a decisive coalition
gains more from later wages than it gives up in claims income. A unit of
compute adds at least `g / γ` times its running cost to output. -/
theorem workers_build_full5 (t : ℕ) (hJ : 0 < topC E x t - baseC E x t) {S : Finset I}
    (hS : VotingPower.Decisive (E.rule.weights (xC E x t)) E.rule.quota S)
    (hg : ∀ j ∈ S, xC E x t j * (E.bc * (blk E x).R (t + 1))
      < E.prod.uc * (E.prod.g / E.prod.γ
          * (E.ℓ j * (E.prod.ω - (1 - x (t + 1) 2) * E.lam (t + 1))
            + xC E x (t + 1) j * (E.prod.α - x (t + 1) 2 * E.lam (t + 1)))
        - xC E x (t + 1) j * (1 - E.prod.g))) :
    x t 3 = 1 := by
  by_contra hne
  have hc := hz.toConsistent5
  have hx := hc.box
  have hP := h.mreg
  have hθ := (hx t).2.2.2.1
  have hlt : x t 3 < 1 := lt_of_le_of_ne hθ.2 hne
  have hK := K_pos h hx (t + 1)
  have hb := h.bc_pos
  obtain ⟨hC1, hD1⟩ := capNext_dem h hx t hJ (θ := 1) ⟨zero_le_one, le_rfl⟩
  obtain ⟨hC2, hD2⟩ := capNext_dem h hx t hJ hθ
  have hR : 0 < (blk E x).R (t + 1) := h.Rlo_pos.trans_le (ret_mem h hx (t + 1)).1
  have hu : 0 < E.prod.uc := hP.uc_pos
  have hbse := hP.bs_pos hK
  have hdC : capNextC E x t 1 - capNextC E x t (x t 3)
      = (1 - x t 3) * (topC E x t - baseC E x t) / E.bc := by
    unfold capNextC spend; ring
  have hdCp : 0 < capNextC E x t 1 - capNextC E x t (x t 3) := by
    rw [hdC]; exact div_pos (mul_pos (by linarith) hJ) hb
  refine hz.invest_unbeaten t 1 ⟨zero_le_one, le_rfl⟩ ⟨S, hS, fun j hj => ?_⟩
  have hx0 : 0 ≤ xC E x t j := claims_nonneg h hx j t
  have hx' : 0 ≤ xC E x (t + 1) j := claims_nonneg h hx j (t + 1)
  have i1 := incNextC_eq (E := E) (x := x) hP t hK hC1 hD1 j
  have i2 := incNextC_eq (E := E) (x := x) hP t hK hC2 hD2 j
  have ht := rpow_tangent (hP.γ_pos.trans_le hP.γ_le_g) hP.g_lt_one hC1 hC2
  have hm : E.prod.g / E.prod.γ * E.prod.uc ≤ E.prod.g * (E.prod.bs (x (t + 1) 0) * capNextC E x t 1 ^ (E.prod.g - 1)) :=
    uc_le_marginal hP hC1 hK hD1
  obtain ⟨hA0, hW0⟩ := split_pos h hx (t + 1)
  have hgj := hg j hj
  set A := E.prod.α - x (t + 1) 2 * E.lam (t + 1) with hA
  set W := E.prod.ω - (1 - x (t + 1) 2) * E.lam (t + 1)
  set c1 := capNextC E x t 1
  set c2 := capNextC E x t (x t 3)
  set B := E.prod.bs (x (t + 1) 0)
  have hY : E.prod.g / E.prod.γ * E.prod.uc * (c1 - c2) ≤ B * c1 ^ E.prod.g - B * c2 ^ E.prod.g := by
    have h1 := mul_le_mul_of_nonneg_left ht hbse.le
    have h2 := mul_le_mul_of_nonneg_right hm hdCp.le
    linarith
  have hcoef : 0 ≤ xC E x (t + 1) j * (A + E.prod.γ) + E.ℓ j * W :=
    add_nonneg (mul_nonneg hx' (by linarith [hP.γ_pos])) (mul_nonneg (h.ℓ_nonneg j) hW0.le)
  have hinc : xC E x t j * (E.bc * (blk E x).R (t + 1)) * (c1 - c2)
      < incNextC E x t 1 j - incNextC E x t (x t 3) j := by
    rw [i1, i2]
    have h1 := mul_le_mul_of_nonneg_left hY hcoef
    have h2 := mul_lt_mul_of_pos_right hgj hdCp
    have hγ := hP.γ_pos.ne'
    have h3 : E.prod.uc * (E.prod.g / E.prod.γ * (E.ℓ j * W + xC E x (t + 1) j * A)
        - xC E x (t + 1) j * (1 - E.prod.g)) * (c1 - c2)
        = (xC E x (t + 1) j * (A + E.prod.γ) + E.ℓ j * W)
            * (E.prod.g / E.prod.γ * E.prod.uc * (c1 - c2))
          - xC E x (t + 1) j * (E.prod.uc * (c1 - c2)) := by field_simp; ring
    rw [h3] at h2
    linarith
  have hdiv := div_lt_div_of_pos_right hinc hR
  have e : xC E x t j * (E.bc * (blk E x).R (t + 1)) * (c1 - c2) / (blk E x).R (t + 1)
      = xC E x t j * ((1 - x t 3) * (topC E x t - baseC E x t)) := by
    rw [hdC]; field_simp
  rw [e] at hdiv
  have h7 : IC E x t - spend E x t 1 = -((1 - x t 3) * (topC E x t - baseC E x t)) := by
    unfold IC spend; ring
  have h8 : IC E x t - spend E x t (x t 3) = 0 := sub_self _
  unfold payIC
  rw [sub_self, zero_div, h7, h8]
  linarith

omit [Nonempty I] in
/-- When all useful investment is made and the rent can pay for it, capacity
meets next date's demand and the rent there is zero. -/
theorem full_meets_demand5 (t : ℕ) (hfull : x t 3 = 1)
    (hgap : (1 - E.dc) * x t 1 ≤ E.prod.D (x (t + 1) 0))
    (hpay : E.bc * (E.prod.D (x (t + 1) 0) - (1 - E.dc) * x t 1) ≤ rnC E x t) :
    x (t + 1) 1 = E.prod.D (x (t + 1) 0) ∧ rnC E x (t + 1) = 0 := by
  have hc := hz.toConsistent5
  have hu : topC E x t = E.bc * (E.prod.D (x (t + 1) 0) - (1 - E.dc) * x t 1) := by
    unfold topC; rw [max_eq_right (by linarith), min_eq_right hpay]
  have hI : IC E x t = topC E x t := by unfold IC spend; rw [hfull]; ring
  have hC : x (t + 1) 1 = E.prod.D (x (t + 1) 0) := by
    rw [capacity_law5 hc, hI, hu]
    field_simp [h.bc_pos.ne']
    ring
  exact ⟨hC, le_antisymm (not_lt.mp fun hr => absurd
    ((h.mreg.rn_pos_iff (C_pos h hc.box _) (K_pos h hc.box _)).mp hr) (not_lt.mpr hC.ge))
    (h.mreg.rn_nonneg (C_pos h hc.box _) (K_pos h hc.box _))⟩

end Effects

end CompleteLoopVoteCRRAChain

#print axioms CompleteLoopVoteCRRAChain.block_eq
#print axioms CompleteLoopVoteCRRAChain.Kp_eq
#print axioms CompleteLoopVoteCRRAChain.RK_eq
#print axioms CompleteLoopVoteCRRAChain.res_eq5
#print axioms CompleteLoopVoteCRRAChain.wage_eq
#print axioms CompleteLoopVoteCRRAChain.Om_eq5
#print axioms CompleteLoopVoteCRRAChain.Fj_eq5
#print axioms CompleteLoopVoteCRRAChain.wealth_eq5
#print axioms CompleteLoopVoteCRRAChain.capacity_law5
#print axioms CompleteLoopVoteCRRAChain.capNext_path5
#print axioms CompleteLoopVoteCRRAChain.xC_sum
#print axioms CompleteLoopVoteCRRAChain.xC_zero
#print axioms CompleteLoopVoteCRRAChain.payTC_path
#print axioms CompleteLoopVoteCRRAChain.payIC_path
#print axioms CompleteLoopVoteCRRAChain.goods5
#print axioms CompleteLoopVoteCRRAChain.value_lt_iff
#print axioms CompleteLoopVoteCRRAChain.payTC_pos
#print axioms CompleteLoopVoteCRRAChain.split_vote_is_utility_vote5
#print axioms CompleteLoopVoteCRRAChain.invest_vote_is_utility_vote5
#print axioms CompleteLoopVoteCRRAChain.vote_chain5_closes
#print axioms CompleteLoopVoteCRRAChain.fixed_labour_clears
#print axioms CompleteLoopVoteCRRAChain.vote_chain5_exists
#print axioms CompleteLoopVoteCRRAChain.split_top5
#print axioms CompleteLoopVoteCRRAChain.split_bottom5
#print axioms CompleteLoopVoteCRRAChain.incNextC_eq
#print axioms CompleteLoopVoteCRRAChain.owners_keep_scarce5
#print axioms CompleteLoopVoteCRRAChain.workers_build_full5
#print axioms CompleteLoopVoteCRRAChain.full_meets_demand5
