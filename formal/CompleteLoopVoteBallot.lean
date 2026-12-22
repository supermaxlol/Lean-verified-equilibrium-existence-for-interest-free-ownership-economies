/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteEconomy

/-!
# What each household wants from the vote

Two questions are voted on at every date, one at a time: how the upkeep
levy is split between capital income and wages, and how much of the
useful compute investment is made out of rent.

A household ranks the options by its own lifetime wealth at the coming
returns and wages. That ranking is its utility ranking: the utility of
its log plan rises exactly with its wealth (`planU_lt_iff`,
**PROVED**), among options that leave it positive wealth, and at the
option in force the plan is the household's plan in the economy
(`planU_path`). `CompleteLoopVoteChain` states this for each vote.

- `payT`: lifetime wealth as a function of the split. The date's output
  is already fixed by capital and capacity, so the split only moves who
  pays. A household gains from moving the levy to capital income exactly
  when its labour share exceeds its claim share (`payT_sub`).
- `payI`: lifetime wealth as a function of the investment share. The
  household gives up its claim share of the rent invested, and gets its
  share of the income that the added capacity brings next date, valued at
  the return on claims. The income is that of the cleared compute market
  at the new capacity. `payI_le` (**PROVED**): the gain from any other
  share is at most its distance times the household's marginal gain.

**The limits of this vote.** A voter takes the coming returns, wages and
votes as given, and counts what added capacity does to income at the next
date only. A voter who also foresaw how the vote moves later prices and
later votes is a different and harder problem, and is OPEN here.

- `Carries`: an option beats the option in force when some coalition,
  decisive under the rule (Stage 1081), strictly prefers it. This is
  Stage 1265's `Beats` for options that are numbers.
- `ballot_limit` (**PROVED**): the limit of smoothed majority steps is an
  option that no other option beats.
-/

namespace CompleteLoopVoteBallot

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopSavingWorkers CompleteLoopVoteShares
  CompleteLoopProduction CompleteLoopRationed CompleteLoopJoins CompleteLoopWorkers
  CompleteLoopVoteEconomy

/-! ## Utility ranks options by wealth -/

/-- Utility over `T` dates of the log plan started with wealth `W`, when the
returns ahead are `R 0, R 1, …`. -/
noncomputable def planU (β : ℝ) (R : ℕ → ℝ) (W : ℝ) (T : ℕ) : ℝ :=
  util β (fun s => (1 - β) * (W * ∏ r ∈ range s, β * R r)) T

/-- **Utility ranks by wealth (PROVED).** -/
theorem planU_lt_iff {β : ℝ} (hβ : 0 < β) (hβ1 : β < 1) {R : ℕ → ℝ} (hR : ∀ s, 0 < R s)
    {W W' : ℝ} (hW : 0 < W) (hW' : 0 < W') {T : ℕ} (hT : 0 < T) :
    planU β R W T < planU β R W' T ↔ W < W' := by
  have hsum : 0 < ∑ s ∈ range T, β ^ s :=
    sum_pos (fun s _ => pow_pos hβ s) (nonempty_range_iff.mpr hT.ne')
  have key : ∀ X, 0 < X → planU β R X T
      = (∑ s ∈ range T, β ^ s) * Real.log X
        + ∑ s ∈ range T, β ^ s * Real.log ((1 - β) * ∏ r ∈ range s, β * R r) := by
    intro X hX
    unfold planU util
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only
    have hp : 0 < ∏ r ∈ range s, β * R r := prod_pos fun r _ => mul_pos hβ (hR r)
    have h1 : 0 < (1 - β) * ∏ r ∈ range s, β * R r := mul_pos (by linarith) hp
    rw [show (1 - β) * (X * ∏ r ∈ range s, β * R r) = X * ((1 - β) * ∏ r ∈ range s, β * R r) by ring,
      Real.log_mul hX.ne' h1.ne']
    ring
  rw [key W hW, key W' hW', add_lt_add_iff_right, mul_lt_mul_iff_right₀ hsum,
    Real.log_lt_log_iff hW hW']

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-! ## Payoffs -/

section Defs

variable (E : VoteEcon I κ J) (z : Path)

/-- Claim shares at date `t`. -/
noncomputable def xV (t : ℕ) (j : I) : ℝ := claimShare E.P E.ℓ (aP z) j t

/-- Household `j`'s lifetime wealth when the split at date `t` is `τ`. -/
noncomputable def payT (t : ℕ) (τ : ℝ) (j : I) : ℝ :=
  xV E z t j * ((E.P.α - τ * E.lam t) * YV E z t + (rnV E z t - IV E z t))
    + E.ℓ j * ((1 - E.P.α - E.P.γ - (1 - τ) * E.lam t) * YV E z t + (HV E z t - wV E z t))

/-- Next date's capacity when the investment share at date `t` is `θ`. -/
noncomputable def capNext (t : ℕ) (θ : ℝ) : ℝ :=
  (1 - E.dc) * CV E z t + θ * useful E z t / E.bc

/-- Household `j`'s income at the next date, from the compute market that
clears there at the capacity `capNext t θ`. -/
noncomputable def incNext (t : ℕ) (θ : ℝ) (j : I) : ℝ :=
  xV E z (t + 1) j * ((E.P.α - z (t + 1) 1 * E.lam (t + 1))
      * outC E.P (capNext E z t θ) (KV E z (t + 1))
      + (rentC E.P (capNext E z t θ) (KV E z (t + 1)) - IV E z (t + 1)))
    + E.ℓ j * ((1 - E.P.α - E.P.γ - (1 - z (t + 1) 1) * E.lam (t + 1))
      * outC E.P (capNext E z t θ) (KV E z (t + 1)))

/-- Household `j`'s lifetime wealth when the investment share at date `t` is `θ`. -/
noncomputable def payI (t : ℕ) (θ : ℝ) (j : I) : ℝ :=
  wealthV E z j t + xV E z t j * (IV E z t - θ * useful E z t)
    + (incNext E z t θ j - incNext E z t (z t 2) j) / RV E z (t + 1)

/-- The marginal product of capacity at the next date. -/
noncomputable def mpc (t : ℕ) : ℝ :=
  E.P.γ * (bse E.P (KV E z (t + 1)) * CV E z (t + 1) ^ (E.P.γ - 1))

/-- Household `j`'s marginal gain from moving the levy to capital income,
per unit of upkeep. -/
noncomputable def dT (t : ℕ) (j : I) : ℝ := E.ℓ j - xV E z t j

/-- Household `j`'s marginal gain from investment, per unit invested. -/
noncomputable def dI (t : ℕ) (j : I) : ℝ :=
  -xV E z t j + (xV E z (t + 1) j * ((E.P.α - z (t + 1) 1 * E.lam (t + 1)) * mpc E z t
      + (E.P.γ * mpc E z t - uc E.P))
    + E.ℓ j * ((1 - E.P.α - E.P.γ - (1 - z (t + 1) 1) * E.lam (t + 1)) * mpc E z t))
      / (E.bc * RV E z (t + 1))

end Defs

/-- The tangent bound for a concave power. -/
theorem rpow_tangent {g x y : ℝ} (hg : 0 < g) (hg1 : g < 1) (hx : 0 < x) (hy : 0 < y) :
    y ^ g ≤ x ^ g + g * x ^ (g - 1) * (y - x) := by
  have h1 := _root_.rpow_one_add_le_one_add_mul_self (s := y / x - 1)
    (by have := div_pos hy hx; linarith) hg.le hg1.le
  rw [show 1 + (y / x - 1) = y / x by ring, Real.div_rpow hy.le hx.le] at h1
  have hxg := Real.rpow_pos_of_pos hx g
  rw [div_le_iff₀ hxg] at h1
  rw [Real.rpow_sub_one hx.ne']
  calc y ^ g ≤ (1 + g * (y / x - 1)) * x ^ g := h1
    _ = _ := by field_simp

section Props

variable [DecidableEq J] [Nonempty I] {E : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
  (h : VHyp E alo ahi blo bhi) {z : Path} (hz : Consistent E alo ahi z)
include h hz

/-- At the option in force, the payoff is the household's wealth. -/
theorem payT_path (t : ℕ) (j : I) : payT E z t (z t 1) j = wealthV E z j t := by
  rw [wealth_split h hz]
  have e : RV E z t * FV E z j t = xV E z t j * capV E z t := by
    rw [← RK h hz]; unfold FV xV; ring
  rw [e]
  unfold payT
  change xV E z t j * capV E z t + E.ℓ j * (wV E z t + (HV E z t - wV E z t)) = _
  ring

omit h hz [DecidableEq J] [Nonempty I] in
theorem payI_path (hinv : ∀ t, IV E z t = z t 2 * useful E z t) (t : ℕ) (j : I) :
    payI E z t (z t 2) j = wealthV E z j t := by
  unfold payI; rw [hinv]; simp

omit h hz [DecidableEq J] [Nonempty I] in
theorem capNext_path (hinv : ∀ t, IV E z t = z t 2 * useful E z t) (t : ℕ) :
    capNext E z t (z t 2) = CV E z (t + 1) := by
  rw [capacity_law, hinv]; rfl

/-- The household's plan in the economy is its log plan from its wealth. -/
theorem planU_path (j : I) (t T : ℕ) :
    planU (E.P.β j) (fun s => RV E z (t + s + 1)) (wealthV E z j t) T
      = util (E.P.β j) (fun s => cV E z j (t + s)) T := by
  have e : ∀ s, wealthV E z j t * ∏ r ∈ range s, E.P.β j * RV E z (t + r + 1)
      = wealthV E z j (t + s) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [prod_range_succ, ← mul_assoc, ih, show t + (s + 1) = t + s + 1 by omega,
        wealth_succ h hz]
      ring
  unfold planU util
  exact sum_congr rfl fun s _ => by simp only; rw [e]; rfl

omit h hz [DecidableEq J] [Nonempty I] in
/-- **Who gains from the split (PROVED).** -/
theorem payT_sub (t : ℕ) (τ τ' : ℝ) (j : I) :
    payT E z t τ' j - payT E z t τ j = (τ' - τ) * (E.lam t * YV E z t * dT E z t j) := by
  unfold payT dT; ring

theorem capNext_pos (t : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) : 0 < capNext E z t θ := by
  have h1 := mul_pos (sub_pos.mpr h.dc_lt_one) (CV_pos h hz t)
  have h2 := div_nonneg (mul_nonneg hθ (useful_nonneg h hz t)) h.bc_pos.le
  unfold capNext; linarith

omit h hz [DecidableEq J] [Nonempty I] in
/-- With nothing useful to build, everyone is indifferent. -/
theorem payI_flat (t : ℕ) (hJ : useful E z t = 0) (θ : ℝ) (j : I) :
    payI E z t θ j = payI E z t (z t 2) j := by
  unfold payI incNext capNext; rw [hJ]; simp

/-- **The gain from another investment share (PROVED).** -/
theorem payI_le (t : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : I) :
    payI E z t θ j - payI E z t (z t 2) j ≤ (θ - z t 2) * (useful E z t * dI E z t j) := by
  rcases (useful_nonneg h hz t).eq_or_lt with hJ | hJ
  · rw [payI_flat t hJ.symm, ← hJ]; simp
  · have hP := h.reg
    have hz2 := (hz.box t).2.2.1
    have hK := KV_pos h hz (t + 1)
    have hR := RV_pos h hz (t + 1)
    have hb := h.bc_pos
    have hC0 := capNext_path hz.invest t
    have hC := capNext_pos h hz t hθ.1
    have hCz := CV_pos h hz (t + 1)
    have hD := useful_cap h t hJ hθ.2
    have hDz := useful_cap h t hJ hz2.2
    change capNext E z t θ ≤ _ at hD
    change capNext E z t (z t 2) ≤ _ at hDz
    have hbse := bse_pos hP hK
    -- output and rent at both capacities, below demand
    have o1 := outC_binding hP hC hK hD
    have o2 := outC_binding hP (hC0 ▸ hCz : 0 < capNext E z t (z t 2)) hK hDz
    have r1 : rentC E.P (capNext E z t θ) (KV E z (t + 1))
        = E.P.γ * outC E.P (capNext E z t θ) (KV E z (t + 1)) - uc E.P * capNext E z t θ := by
      unfold rentC; rw [min_eq_right hD]
    have r2 : rentC E.P (capNext E z t (z t 2)) (KV E z (t + 1))
        = E.P.γ * outC E.P (capNext E z t (z t 2)) (KV E z (t + 1))
          - uc E.P * capNext E z t (z t 2) := by
      unfold rentC; rw [min_eq_right hDz]
    set Y1 := outC E.P (capNext E z t θ) (KV E z (t + 1)) with hY1
    set Y2 := outC E.P (capNext E z t (z t 2)) (KV E z (t + 1)) with hY2
    set dC := capNext E z t θ - capNext E z t (z t 2) with hdC
    have hdC' : dC = (θ - z t 2) * useful E z t / E.bc := by
      rw [hdC]; unfold capNext; ring
    -- the tangent bound
    have hY : Y1 - Y2 ≤ mpc E z t * dC := by
      have ht := rpow_tangent hP.γ_pos hP.γ_lt_one (hC0 ▸ hCz : 0 < capNext E z t (z t 2)) hC
      have := mul_le_mul_of_nonneg_left ht hbse.le
      rw [o1, o2]
      unfold mpc
      rw [← hC0]
      calc _ ≤ bse E.P (KV E z (t + 1)) * (capNext E z t (z t 2) ^ E.P.γ
            + E.P.γ * capNext E z t (z t 2) ^ (E.P.γ - 1)
              * (capNext E z t θ - capNext E z t (z t 2)))
            - bse E.P (KV E z (t + 1)) * capNext E z t (z t 2) ^ E.P.γ := by linarith
        _ = _ := by rw [hdC]; ring
    have hx' : 0 ≤ xV E z (t + 1) j := shares_nonneg h hz j (t + 1)
    have hc1 := cap_net_pos h (t + 1) (hz.box (t + 1)).2.1
    have hc2 := wage_net_pos h (t + 1) (hz.box (t + 1)).2.1
    set A := E.P.α - z (t + 1) 1 * E.lam (t + 1)
    set W := 1 - E.P.α - E.P.γ - (1 - z (t + 1) 1) * E.lam (t + 1)
    have hinc : incNext E z t θ j - incNext E z t (z t 2) j
        ≤ (xV E z (t + 1) j * (A * mpc E z t + (E.P.γ * mpc E z t - uc E.P))
          + E.ℓ j * (W * mpc E z t)) * dC := by
      have e : incNext E z t θ j - incNext E z t (z t 2) j
          = (xV E z (t + 1) j * (A + E.P.γ) + E.ℓ j * W) * (Y1 - Y2)
            - xV E z (t + 1) j * uc E.P * dC := by
        unfold incNext; rw [r1, r2, hdC]; ring
      rw [e]
      have hcoef : 0 ≤ xV E z (t + 1) j * (A + E.P.γ) + E.ℓ j * W :=
        add_nonneg (mul_nonneg hx' (by linarith [hP.γ_pos])) (mul_nonneg (h.ℓ_nonneg j) hc2.le)
      have := mul_le_mul_of_nonneg_left hY hcoef
      calc _ ≤ (xV E z (t + 1) j * (A + E.P.γ) + E.ℓ j * W) * (mpc E z t * dC)
            - xV E z (t + 1) j * uc E.P * dC := by linarith
        _ = _ := by ring
    have hdiv := div_le_div_of_nonneg_right hinc hR.le
    unfold payI
    rw [sub_self, zero_div, hz.invest t]
    unfold dI
    calc _ ≤ xV E z t j * (z t 2 * useful E z t - θ * useful E z t)
          + (xV E z (t + 1) j * (A * mpc E z t + (E.P.γ * mpc E z t - uc E.P))
            + E.ℓ j * (W * mpc E z t)) * dC / RV E z (t + 1) := by linarith
      _ = _ := by rw [hdC']; field_simp; ring

end Props

/-! ## The ballot -/

/-- Option `o'` carries against option `o` when some coalition decisive
under the rule strictly prefers it, member by member. -/
def Carries (rule : VotingRulesOnMenu.VotingRule I) (x : I → ℝ) (pay : ℝ → I → ℝ) (o' o : ℝ) :
    Prop :=
  ∃ S : Finset I, VotingPower.Decisive (rule.weights x) rule.quota S ∧ ∀ i ∈ S, pay o i < pay o' i

/-- The smoothed vote of one household with marginal gain `r`. -/
noncomputable def sg (n : ℕ) (r : ℝ) : ℝ := n * r / (1 + |n * r|)

theorem sg_cont (n : ℕ) : Continuous (sg n) := by
  unfold sg
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_const.mul continuous_id).abs) fun x => by positivity

theorem sg_abs_le (n : ℕ) (r : ℝ) : |sg n r| ≤ 1 := by
  unfold sg
  rw [abs_div, abs_of_pos (a := 1 + |(n : ℝ) * r|) (by positivity), div_le_one (by positivity)]
  linarith [abs_nonneg ((n : ℝ) * r)]

theorem sg_neg (n : ℕ) (r : ℝ) : sg n (-r) = -sg n r := by
  unfold sg; rw [mul_neg, abs_neg, neg_div]

/-- A household that gains votes in full in the limit. -/
theorem sg_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {d : ℕ → ℝ} {d0 : ℝ}
    (hd : Tendsto d atTop (𝓝 d0)) (h0 : 0 < d0) :
    Tendsto (fun n => sg (N n) (d n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (N n : ℝ) * d n) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hN).atTop_mul_pos h0 hd
  have h2 : Tendsto (fun n : ℕ => 1 - (1 + (N n : ℝ) * d n)⁻¹) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ h1))
  rw [sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually_ge_atTop 0] with n hn
  unfold sg
  rw [abs_of_nonneg hn]
  have : 1 + (N n : ℝ) * d n ≠ 0 := by positivity
  field_simp
  ring

/-- The projection on an interval. -/
noncomputable def clamp (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem clamp_mem {lo hi : ℝ} (h : lo ≤ hi) (x : ℝ) : clamp lo hi x ∈ Set.Icc lo hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clamp_fix_up {lo hi o v : ℝ} (hf : o = clamp lo hi (o + v)) (ho : o < hi) : v ≤ 0 := by
  by_contra hv
  push Not at hv
  have : o < clamp lo hi (o + v) := lt_max_of_lt_right (lt_min ho (by linarith))
  linarith

theorem clamp_fix_down {lo hi o v : ℝ} (hf : o = clamp lo hi (o + v)) (ho : lo < o) : 0 ≤ v := by
  by_contra hv
  push Not at hv
  have : clamp lo hi (o + v) < o := max_lt ho (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  linarith

omit [DecidableEq I] in
/-- One side of the ballot: if the smoothed majority does not push further
in the limit, those who gain hold at most half of the weight. -/
theorem half_weight {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {w : ℕ → I → ℝ} {w0 : I → ℝ} {d : ℕ → I → ℝ} {d0 : I → ℝ}
    (hw : ∀ j, Tendsto (fun n => w n j) atTop (𝓝 (w0 j))) (hwn : ∀ n j, 0 ≤ w n j)
    (hd : ∀ j, Tendsto (fun n => d n j) atTop (𝓝 (d0 j)))
    (hle : ∀ᶠ n in atTop, ∑ j, w n j * sg (N n) (d n j) ≤ 0)
    (S : Finset I) (hS : ∀ j ∈ S, 0 < d0 j) : 2 * ∑ j ∈ S, w0 j ≤ ∑ j, w0 j := by
  classical
  have hsplit : ∀ f : I → ℝ, ∑ j, f j = ∑ j ∈ S, f j + ∑ j ∈ Sᶜ, f j := fun f =>
    (sum_add_sum_compl S f).symm
  have hlim : Tendsto (fun n => ∑ j ∈ S, w n j * sg (N n) (d n j) - ∑ j ∈ Sᶜ, w n j) atTop
      (𝓝 (∑ j ∈ S, w0 j * 1 - ∑ j ∈ Sᶜ, w0 j)) :=
    (tendsto_finsetSum _ fun j hj => (hw j).mul (sg_tendsto hN (hd j) (hS j hj))).sub
      (tendsto_finsetSum _ fun j _ => hw j)
  have hle0 : ∑ j ∈ S, w0 j * 1 - ∑ j ∈ Sᶜ, w0 j ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hle] with n hn
    rw [hsplit] at hn
    have : -∑ j ∈ Sᶜ, w n j ≤ ∑ j ∈ Sᶜ, w n j * sg (N n) (d n j) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun j _ => ?_
      have := (abs_le.mp (sg_abs_le (N n) (d n j))).1
      nlinarith [hwn n j]
    linarith
  simp only [mul_one] at hle0
  rw [hsplit w0]
  linarith

/-- **The limit of smoothed majority steps is unbeaten (PROVED).** -/
theorem ballot_limit {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (rule : VotingRulesOnMenu.VotingRule I) (hq : 1 / 2 ≤ rule.quota)
    {lo hi : ℝ} {o : ℕ → ℝ} {o0 : ℝ} (ho : Tendsto o atTop (𝓝 o0))
    {x : ℕ → I → ℝ} {x0 : I → ℝ} (hxn : ∀ n j, 0 ≤ x n j) (hx0 : ∀ j, 0 ≤ x0 j)
    (hw : ∀ j, Tendsto (fun n => rule.weights (x n) j) atTop (𝓝 (rule.weights x0 j)))
    {d : ℕ → I → ℝ} {d0 : I → ℝ} (hd : ∀ j, Tendsto (fun n => d n j) atTop (𝓝 (d0 j)))
    (hfix : ∀ᶠ n in atTop, o n = clamp lo hi (o n + ∑ j, rule.weights (x n) j * sg (N n) (d n j)))
    {pay : ℝ → I → ℝ} {o' c : ℝ} (hc : 0 ≤ c) (ho' : o' ∈ Set.Icc lo hi)
    (hpay : ∀ j, pay o' j - pay o0 j ≤ (o' - o0) * (c * d0 j)) :
    ¬ Carries rule x0 pay o' o0 := by
  rintro ⟨S, hdec, hpref⟩
  have hwn : ∀ n j, 0 ≤ rule.weights (x n) j := fun n j => rule.weights_nonneg _ (hxn n) j
  have hw0 : 0 ≤ ∑ j, rule.weights x0 j := sum_nonneg fun j _ => rule.weights_nonneg _ hx0 j
  have hgain : ∀ j ∈ S, 0 < (o' - o0) * (c * d0 j) := fun j hj => by
    linarith [hpay j, hpref j hj]
  have hbad : 2 * ∑ j ∈ S, rule.weights x0 j ≤ ∑ j, rule.weights x0 j := by
    rcases lt_trichotomy o' o0 with hlt | heq | hgt
    · refine half_weight hN (d := fun n j => -d n j) (d0 := fun j => -d0 j) hw hwn
        (fun j => (hd j).neg) ?_ S fun j hj => ?_
      · filter_upwards [hfix, ho.eventually (lt_mem_nhds (lt_of_le_of_lt ho'.1 hlt))] with n hn hn2
        have := clamp_fix_down hn hn2
        simp only [sg_neg, mul_neg, sum_neg_distrib]
        linarith
      · have h1 := hgain j hj
        have h2 : 0 < o0 - o' := by linarith
        by_contra h3
        push Not at h3
        have : 0 ≤ (o0 - o') * (c * d0 j) := mul_nonneg h2.le (mul_nonneg hc (by linarith))
        linarith
    · have : S = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro j hj
        have := hgain j hj; rw [heq] at this; simp at this
      rw [this]; simpa using hw0
    · refine half_weight hN hw hwn hd ?_ S fun j hj => ?_
      · filter_upwards [hfix, ho.eventually (gt_mem_nhds (lt_of_lt_of_le hgt ho'.2))] with n hn hn2
        exact clamp_fix_up hn hn2
      · have h1 := hgain j hj
        by_contra h3
        push Not at h3
        have : (o' - o0) * (c * d0 j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonneg_of_nonpos hc h3)
        linarith
  unfold VotingPower.Decisive VotingPower.weight at hdec
  nlinarith

/-- **A vote equilibrium.** A consistent path on which, at every date, no
split of the levy and no investment share beats the one in force. -/
structure IsVoteEq (E : VoteEcon I κ J) (alo ahi : ℝ) (z : Path) : Prop
    extends Consistent E alo ahi z where
  split_unbeaten : ∀ t, ∀ τ ∈ Set.Icc E.tlo E.thi,
    ¬ Carries E.rule (xV E z t) (payT E z t) τ (z t 1)
  invest_unbeaten : ∀ t, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ Carries E.rule (xV E z t) (payI E z t) θ (z t 2)

end CompleteLoopVoteBallot

#print axioms CompleteLoopVoteBallot.planU_lt_iff
#print axioms CompleteLoopVoteBallot.rpow_tangent
#print axioms CompleteLoopVoteBallot.payT_path
#print axioms CompleteLoopVoteBallot.payI_path
#print axioms CompleteLoopVoteBallot.capNext_path
#print axioms CompleteLoopVoteBallot.planU_path
#print axioms CompleteLoopVoteBallot.payT_sub
#print axioms CompleteLoopVoteBallot.capNext_pos
#print axioms CompleteLoopVoteBallot.payI_flat
#print axioms CompleteLoopVoteBallot.payI_le
#print axioms CompleteLoopVoteBallot.sg_cont
#print axioms CompleteLoopVoteBallot.sg_abs_le
#print axioms CompleteLoopVoteBallot.sg_neg
#print axioms CompleteLoopVoteBallot.sg_tendsto
#print axioms CompleteLoopVoteBallot.clamp_mem
#print axioms CompleteLoopVoteBallot.clamp_fix_up
#print axioms CompleteLoopVoteBallot.clamp_fix_down
#print axioms CompleteLoopVoteBallot.half_weight
#print axioms CompleteLoopVoteBallot.ballot_limit
