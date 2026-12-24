/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHours
import CompleteLoopVoteEconomy

/-!
# The labour market of one date, at any capital, capacity and wage levy

**Status: PROVED.**

`CompleteLoopHours` clears the labour market at a constant wage levy and a
constant compute capacity. The votes of `CompleteLoopVoteEconomy` change
both from date to date. This file states the market of a single date with
three inputs: capital `K`, compute capacity `C` and the wage levy rate `τ`,
a share of output. Everything else is read from them: labour, output,
compute rent, the net wage and each household's hours. Nothing in `HEcon`
that this file uses depends on a date.

## How it fits the votes

Capacity enters through `CompleteLoopVoteEconomy.atCap`, and output and rent
are that file's `outC` and `rentC` at the labour households choose
(`YM_eq_outC`, `rentM_eq_rent`). In the votes the levy is `λ` and the voted
split puts the part `s` on capital income, so the wage levy is
`τ = (1 - s) λ`. The votes' own condition that wages can pay their part is
`τ < 1 - α - γ`, the condition used here (`split_room`).

## Results

- `market_clears` (**PROVED**): at every `K > 0`, `C > 0` and
  `0 ≤ τ < 1 - α - γ`, each household's hours are its one best choice at the
  net wage, labour clears at one positive level only, output uses that
  labour and the compute that fits capacity, the wage is labour's marginal
  product less the levy, rent is positive exactly when capacity binds, net
  pay is `(1-α-γ-τ) Y`, the levy raises `τ Y`, and factor payments use up
  output.
- `NM_contOn`, `YM_contOn`, `rentM_contOn`, `wM_contOn`, `hM_contOn`,
  `netPay_contOn`, `workCost_contOn` (**PROVED**): labour, output, rent, the
  net wage, hours, net pay and the cost of work are jointly continuous in
  `(K, C, τ)`.
- `levy_moves_hours` (**PROVED**): a higher levy rate lowers that date's
  labour, output and every worker's hours, and never raises rent.
- `dated_levy_moves_its_date` (**PROVED**): with capital and capacity held
  fixed at every date, raising the rate at one date lowers hours at that
  date. The other dates are unchanged by construction. In equilibrium the
  levy moves saving, so later capital and later hours move too.
- `capacity_mono` (**PROVED**): more capacity never lowers labour or output.
- `retM_strictAnti` (**PROVED**): the return `α Y/K + 1 - δ` falls strictly
  with capital. `resM_props`: households' resources net of the cost of work
  are positive and rise strictly with capital.
- `retR_strictAnti` (**PROVED**): the return with compute rent paid to
  claims, `(α Y + rent + (1-δ) K)/K`, falls strictly with capital too, also
  across the capital level at which capacity starts to bind. It equals
  `retM` when capacity is slack (`retR_slack`).
- `YM_corners`, `retM_corners`, `rentM_corners`, `retR_bounds` (**PROVED**):
  bounds on output, both returns and rent that hold for every capital in
  `[m, M]`, capacity in `[Clo, Chi]` and levy rate in `[τlo, τhi]`. Output
  and `retM` lie between their values at two corners of that box.
- `market_witness` (**PROVED**, non-vacuity): one economy at three points.
  Capacity is slack in one and binds in another, with positive rent. In the
  third only the levy rate differs from the first, and labour is a quarter.

## NEGATIVE

- `one_rate_for_all_dates_NEGATIVE`: drop the date's own levy rate. Hours
  chosen at one rate are strictly worse than the date's own at another rate,
  for every household that can work.
- `CompleteLoopHours.full_wage_levy_NEGATIVE` covers `τ = 1 - α - γ`.

## Limits

- This is one date. Capital, capacity and the levy rate are given. The
  dated household side is `CompleteLoopVoteHouseholds`, and nothing here
  joins the two.
- Wealth does not change hours, as in `CompleteLoopHours`.
- Continuity is on `τ < 1 - α - γ`. At the bound itself nobody works.
-/

namespace CompleteLoopHoursMarket

open Filter Topology Finset Set
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopJoins CompleteLoopHours CompleteLoopVoteEconomy

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## The market of one date -/

/-- The economy with compute capacity `C` and wage levy rate `τ`. -/
noncomputable def mkt (E : HEcon I κ J) (C τ : ℝ) : HEcon I κ J :=
  { E with P := atCap E.P C, τ := τ }

section Defs

variable (E : HEcon I κ J) (K C τ : ℝ)

/-- Labour. -/
noncomputable def NM : ℝ := LN (mkt E C τ) K
/-- Output. -/
noncomputable def YM : ℝ := YH (mkt E C τ) K
/-- Compute rent. -/
noncomputable def rentM : ℝ := rentC (atL E.P (NM E K C τ)) C K
/-- The net wage per efficiency hour. -/
noncomputable def wM : ℝ := wK (mkt E C τ) K
/-- Household `j`'s hours. -/
noncomputable def hM (j : I) : ℝ := nK (mkt E C τ) j K
/-- Net pay of all households. -/
noncomputable def netPay : ℝ := ∑ j, wM E K C τ * E.e j * hM E K C τ j
/-- The cost of work of all households, in goods. -/
noncomputable def workCost : ℝ := ∑ j, cost E.ψ (E.χ j) (hM E K C τ j)

end Defs

/-- The inputs at which the market is stated. -/
def Dom (E : HEcon I κ J) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 < 1 - E.P.α - E.P.γ}

section Market

variable {E : HEcon I κ J} (H : HReg E)
include H

theorem mkt_reg {C τ : ℝ} (hC : 0 < C) (h0 : 0 ≤ τ) (h1 : τ < 1 - E.P.α - E.P.γ) :
    HReg (mkt E C τ) :=
  { reg := atCap_regular H.reg hC, δ_nonneg := H.δ_nonneg, ψ_pos := H.ψ_pos,
    e_nonneg := H.e_nonneg, works := H.works, χ_pos := H.χ_pos, τ_nonneg := h0, wage_room := h1 }

theorem αγ_lt : E.P.α + E.P.γ < 1 := by linarith [one_sub_ag_pos H]

theorem NM_pos {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : 0 < NM E K C τ := LN_pos (mkt_reg H hC h0 h1) hK

/-- Output is the votes' output at capacity `C`, at the labour households choose. -/
theorem YM_eq_outC {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : YM E K C τ = outC (atL E.P (NM E K C τ)) C K :=
  (outC_eq (atL_regular H.reg (NM_pos H hK hC h0 h1)) C K).symm

/-- Rent is the rent of the cleared compute market at chosen labour. -/
theorem rentM_eq_rent [DecidableEq J] {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) :
    rentM E K C τ = rent (atCap (atL E.P (NM E K C τ)) C) K :=
  rentC_eq (atL_regular H.reg (NM_pos H hK hC h0 h1)) (αγ_lt H) hC hK

theorem netPay_eq {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) :
    netPay E K C τ = (1 - E.P.α - E.P.γ - τ) * YM E K C τ := by
  have H' := mkt_reg H hC h0 h1
  have e : ∀ j, wM E K C τ * E.e j * hM E K C τ j
      = ell (mkt E C τ) j * ((1 - E.P.α - E.P.γ - τ) * YM E K C τ) := fun j => net_pay H' hK j
  unfold netPay
  simp only [e]
  rw [← Finset.sum_mul, ell_sum H', one_mul]

theorem workCost_eq {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) :
    workCost E K C τ = E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - τ) * YM E K C τ) := by
  have H' := mkt_reg H hC h0 h1
  have e : ∀ j, cost E.ψ (E.χ j) (hM E K C τ j)
      = ell (mkt E C τ) j * (E.ψ / (1 + E.ψ) * ((1 - E.P.α - E.P.γ - τ) * YM E K C τ)) :=
    fun j => (cost_share H' hK j).trans (by
      show E.ψ / (1 + E.ψ) * (ell (mkt E C τ) j * ((1 - E.P.α - E.P.γ - τ) * YM E K C τ)) = _
      ring)
  unfold workCost
  simp only [e]
  rw [← Finset.sum_mul, ell_sum H', one_mul]

end Market

/-- **What the market of one date delivers** at `(K, C, τ)`. -/
def MarketProps [DecidableEq J] (E : HEcon I κ J) (K C τ : ℝ) : Prop :=
  -- each household's hours are its one best choice at the net wage
  (∀ j n, 0 ≤ n →
    wM E K C τ * E.e j * n - cost E.ψ (E.χ j) n
      ≤ wM E K C τ * E.e j * hM E K C τ j - cost E.ψ (E.χ j) (hM E K C τ j) ∧
    (wM E K C τ * E.e j * n - cost E.ψ (E.χ j) n
      = wM E K C τ * E.e j * hM E K C τ j - cost E.ψ (E.χ j) (hM E K C τ j) →
      n = hM E K C τ j)) ∧
  -- labour clears, at one positive level only
  (0 < NM E K C τ ∧ ∑ j, E.e j * hM E K C τ j = NM E K C τ ∧
    ∀ N, 0 < N →
      supply E ((1 - E.P.α - E.P.γ - τ) * outC (atL E.P N) C K / N) = N → N = NM E K C τ) ∧
  -- output uses that labour and that capacity
  (0 < YM E K C τ ∧ YM E K C τ = outC (atL E.P (NM E K C τ)) C K) ∧
  -- the net wage is labour's marginal product at the market's compute, less the levy
  (0 < wM E K C τ ∧ wM E K C τ = (1 - τ / (1 - E.P.α - E.P.γ))
    * ComputeAugmentedProduction.wageC E.P.A E.P.α E.P.γ K (NM E K C τ)
      (min (computeAt (atL E.P (NM E K C τ)) K) C)) ∧
  -- rent is that of the cleared compute market, and positive exactly when capacity binds
  (rentM E K C τ = rent (atCap (atL E.P (NM E K C τ)) C) K ∧ 0 ≤ rentM E K C τ ∧
    (0 < rentM E K C τ ↔ C < computeAt (atL E.P (NM E K C τ)) K)) ∧
  -- net pay, the levy raised, and output used up by capital, net pay, the levy, compute and rent
  (netPay E K C τ = (1 - E.P.α - E.P.γ - τ) * YM E K C τ ∧
    (∑ j, τ / (1 - E.P.α - E.P.γ) * grossW (mkt E C τ) K (NM E K C τ) * E.e j * hM E K C τ j)
      = τ * YM E K C τ ∧
    E.P.α * YM E K C τ + netPay E K C τ + τ * YM E K C τ
      + uc E.P * min (computeAt (atL E.P (NM E K C τ)) K) C + rentM E K C τ = YM E K C τ)

/-- **The market of one date clears (PROVED)** at every capital, capacity
and wage levy rate below labour's share. -/
theorem market_clears [DecidableEq J] {E : HEcon I κ J} (H : HReg E) {K C τ : ℝ} (hK : 0 < K)
    (hC : 0 < C) (h0 : 0 ≤ τ) (h1 : τ < 1 - E.P.α - E.P.γ) : MarketProps E K C τ := by
  have H' := mkt_reg H hC h0 h1
  have hN := NM_pos H hK hC h0 h1
  have hPN := atL_regular H.reg hN
  have hag := one_sub_ag_pos H
  have hY : YM E K C τ = outC (atL E.P (NM E K C τ)) C K := YM_eq_outC H hK hC h0 h1
  have hgross : grossW (mkt E C τ) K (NM E K C τ)
      = (1 - E.P.α - E.P.γ) * YM E K C τ / NM E K C τ := rfl
  refine ⟨fun j n hn => hrs_best H.ψ_pos (H.χ_pos j)
      (mul_nonneg (wK_pos H' hK).le (H.e_nonneg j)) hn,
    ⟨hN, labour_clears H' hK, fun N hN' h => (labour_clears_iff H' hK hN').mp ?_⟩,
    ⟨YH_pos H' hK, hY⟩, ⟨wK_pos H' hK, ?_⟩,
    ⟨rentM_eq_rent H hK hC h0 h1, rentC_nonneg hPN (αγ_lt H) hC hK,
      rentC_pos_iff hPN (αγ_lt H) hC hK⟩,
    netPay_eq H hK hC h0 h1, ?_, ?_⟩
  · have e : outC (atL E.P N) C K = outR (atL (mkt E C τ).P N) K :=
      outC_eq (atL_regular H.reg hN') C K
    rw [e] at h
    exact h
  · have e := grossW_marginal (atCap_regular H.reg hC) hK hN
    have q := clearQ (atCap_regular hPN hC) hK
    rw [capTot_atCap (capTot_pos hPN)] at q
    have q' : (clearPC (atL (atCap E.P C) (NM E K C τ)) K).2
        = min (computeAt (atL E.P (NM E K C τ)) K) C := q
    rw [q'] at e
    rw [show ComputeAugmentedProduction.wageC E.P.A E.P.α E.P.γ K (NM E K C τ)
        (min (computeAt (atL E.P (NM E K C τ)) K) C)
      = (1 - E.P.α - E.P.γ) * YM E K C τ / NM E K C τ from e.symm]
    show (1 - E.P.α - E.P.γ - τ) * YM E K C τ / NM E K C τ = _
    field_simp
  · have e : ∀ j, τ / (1 - E.P.α - E.P.γ) * grossW (mkt E C τ) K (NM E K C τ) * E.e j * hM E K C τ j
        = ell (mkt E C τ) j * (τ * YM E K C τ) := fun j => by
      have hs : E.e j * hM E K C τ j = ell (mkt E C τ) j * NM E K C τ := ehours_share H' hK j
      rw [mul_assoc, hs, hgross]
      field_simp
    simp only [e]
    rw [← Finset.sum_mul, ell_sum H', one_mul]
  · rw [netPay_eq H hK hC h0 h1]
    have : rentM E K C τ = E.P.γ * YM E K C τ
        - uc E.P * min (computeAt (atL E.P (NM E K C τ)) K) C := by
      rw [hY]; rfl
    rw [this]
    ring

/-- The votes' condition that wages can pay their part of the levy is the
room this market needs, with the wage levy `(1 - s) λ`. -/
theorem split_room [DecidableEq I] {V : VoteEcon I κ J} {alo ahi blo bhi : ℝ}
    (h : VHyp V alo ahi blo bhi) (t : ℕ) {s : ℝ} (hs : s ∈ Set.Icc V.tlo V.thi) :
    0 ≤ (1 - s) * V.lam t ∧ (1 - s) * V.lam t < 1 - V.P.α - V.P.γ :=
  ⟨mul_nonneg (by linarith [hs.2, h.thi_le_one]) (h.lam_nonneg t),
    by linarith [wage_net_pos h t hs]⟩

/-! ## Joint continuity in capital, capacity and the levy rate -/

section Cont

variable {E : HEcon I κ J} (H : HReg E)
include H

/-- The clearing level of labour, written out. -/
theorem NM_formula {K C τ : ℝ} : NM E K C τ
    = min ((Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - τ) * D1 E.P * K ^ theta E.P)
        ^ (1 / (qx E - r1 E.P)))
      ((Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - τ) * (E.P.A * C ^ E.P.γ) * K ^ E.P.α)
        ^ (1 / (qx E - r2 E.P))) := by
  have e : D2 (atCap E.P C) = E.P.A * C ^ E.P.γ := by
    unfold D2; rw [capTot_atCap (capTot_pos H.reg)]; rfl
  rw [← e]
  rfl

theorem NM_contOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => NM E p.1 p.2.1 p.2.2) (Dom E) := by
  have hT := Real.rpow_pos_of_pos (Th_pos H) (1 / E.ψ)
  have hD := D1_pos H.reg
  have hA := H.reg.A_pos
  have hroom : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - p.2.2)) (Dom E) := by fun_prop
  have hK : ∀ a : ℝ, ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1 ^ a) (Dom E) := fun a =>
    continuousOn_fst.rpow_const fun p hp => Or.inl hp.1.ne'
  have hCc : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1 ^ E.P.γ) (Dom E) :=
    (continuous_fst.comp continuous_snd).continuousOn.rpow_const fun p hp => Or.inl hp.2.1.ne'
  have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      (Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - p.2.2) * D1 E.P * p.1 ^ theta E.P)
        ^ (1 / (qx E - r1 E.P))) (Dom E) := by
    refine ((hroom.mul continuousOn_const).mul (hK _)).rpow_const fun p hp => Or.inl ?_
    exact (mul_pos (mul_pos (mul_pos hT (sub_pos.mpr hp.2.2.2)) hD)
      (Real.rpow_pos_of_pos hp.1 _)).ne'
  have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      (Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - p.2.2) * (E.P.A * p.2.1 ^ E.P.γ) * p.1 ^ E.P.α)
        ^ (1 / (qx E - r2 E.P))) (Dom E) := by
    refine ((hroom.mul (continuousOn_const.mul hCc)).mul (hK _)).rpow_const
      fun p hp => Or.inl ?_
    exact (mul_pos (mul_pos (mul_pos hT (sub_pos.mpr hp.2.2.2))
      (mul_pos hA (Real.rpow_pos_of_pos hp.2.1 _))) (Real.rpow_pos_of_pos hp.1 _)).ne'
  exact (h1.inf h2).congr fun p _ => NM_formula H

theorem NM_ne {p : ℝ × ℝ × ℝ} (hp : p ∈ Dom E) : NM E p.1 p.2.1 p.2.2 ≠ 0 :=
  (NM_pos H hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).ne'

theorem YM_contOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => YM E p.1 p.2.1 p.2.2) (Dom E) := by
  have hT := Real.rpow_pos_of_pos (Th_pos H) (1 / E.ψ)
  have h : ContinuousOn (fun p : ℝ × ℝ × ℝ => NM E p.1 p.2.1 p.2.2 ^ qx E
      / (Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - p.2.2))) (Dom E) := by
    refine ((NM_contOn H).rpow_const fun p hp => Or.inl (NM_ne H hp)).div (by fun_prop) ?_
    intro p hp
    exact (mul_pos hT (sub_pos.mpr hp.2.2.2)).ne'
  exact h.congr fun p hp => YH_eq (mkt_reg H hp.2.1 hp.2.2.1 hp.2.2.2) hp.1

theorem wM_contOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => wM E p.1 p.2.1 p.2.2) (Dom E) := by
  have h : ContinuousOn (fun p : ℝ × ℝ × ℝ => (1 - E.P.α - E.P.γ - p.2.2)
      * YM E p.1 p.2.1 p.2.2 / NM E p.1 p.2.1 p.2.2) (Dom E) :=
    (ContinuousOn.mul (by fun_prop) (YM_contOn H)).div (NM_contOn H) fun p hp => NM_ne H hp
  exact h.congr fun p _ => rfl

theorem hM_contOn (j : I) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => hM E p.1 p.2.1 p.2.2 j) (Dom E) := by
  have h : ContinuousOn (fun p : ℝ × ℝ × ℝ => (wM E p.1 p.2.1 p.2.2 * E.e j / E.χ j) ^ E.ψ)
      (Dom E) :=
    (((wM_contOn H).mul continuousOn_const).div_const _).rpow_const
      fun p _ => Or.inr H.ψ_pos.le
  exact h.congr fun p _ => rfl

theorem netPay_contOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => netPay E p.1 p.2.1 p.2.2) (Dom E) :=
  continuousOn_finsetSum _ fun j _ =>
    ((wM_contOn H).mul continuousOn_const).mul (hM_contOn H j)

theorem workCost_contOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => workCost E p.1 p.2.1 p.2.2) (Dom E) := by
  have hq : 0 ≤ 1 + 1 / E.ψ := by linarith [exp_gt_one H.ψ_pos]
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (continuousOn_const.mul ((hM_contOn H j).rpow_const fun p _ => Or.inr hq)).div_const _

/-- Compute demand at chosen labour is jointly continuous. -/
theorem compute_contOn : ContinuousOn
    (fun p : ℝ × ℝ × ℝ => computeAt (atL E.P (NM E p.1 p.2.1 p.2.2)) p.1) (Dom E) := by
  have hA := H.reg.A_pos
  have hγ := H.reg.γ_pos
  have hu : 0 < uc E.P := H.reg.unitCost_pos
  have h : ContinuousOn (fun p : ℝ × ℝ × ℝ => (E.P.γ * (E.P.A * p.1 ^ E.P.α
      * NM E p.1 p.2.1 p.2.2 ^ (1 - E.P.α - E.P.γ)) / uc E.P) ^ (1 / (1 - E.P.γ))) (Dom E) := by
    refine ((continuousOn_const.mul ((continuousOn_const.mul (continuousOn_fst.rpow_const
      fun p hp => Or.inl hp.1.ne')).mul ((NM_contOn H).rpow_const
        fun p hp => Or.inl (NM_ne H hp)))).div_const _).rpow_const fun p hp => Or.inl ?_
    exact (div_pos (mul_pos hγ (mul_pos (mul_pos hA (Real.rpow_pos_of_pos hp.1 _))
      (Real.rpow_pos_of_pos (NM_pos H hp.1 hp.2.1 hp.2.2.1 hp.2.2.2) _))) hu).ne'
  exact h.congr fun p _ => rfl

theorem rentM_contOn : ContinuousOn (fun p : ℝ × ℝ × ℝ => rentM E p.1 p.2.1 p.2.2) (Dom E) := by
  have h : ContinuousOn (fun p : ℝ × ℝ × ℝ => E.P.γ * YM E p.1 p.2.1 p.2.2
      - uc E.P * min (computeAt (atL E.P (NM E p.1 p.2.1 p.2.2)) p.1) p.2.1) (Dom E) :=
    (continuousOn_const.mul (YM_contOn H)).sub (continuousOn_const.mul
      ((compute_contOn H).inf (continuous_fst.comp continuous_snd).continuousOn))
  refine h.congr fun p hp => ?_
  simp only
  rw [YM_eq_outC H hp.1 hp.2.1 hp.2.2.1 hp.2.2.2]
  rfl

end Cont

/-! ## What the levy rate and capacity of a date do -/

section Compare

variable {E : HEcon I κ J} (H : HReg E)
include H

omit H in
theorem base_mono_N {P : CanonicalPrimitives I κ J} (hP : Regular P) (hag : 0 ≤ 1 - P.α - P.γ)
    {K N N' : ℝ} (hK : 0 < K) (hN : 0 < N) (h : N ≤ N') : bse (atL P N) K ≤ bse (atL P N') K := by
  have h1 := Real.rpow_le_rpow hN.le h hag
  have h2 := mul_pos hP.A_pos (Real.rpow_pos_of_pos hK P.α)
  exact mul_le_mul_of_nonneg_left h1 h2.le

omit H in
/-- More labour never lowers compute rent at a given capital and capacity. -/
theorem rentC_mono_N [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
    (hαγ : P.α + P.γ < 1) {K C N N' : ℝ} (hK : 0 < K) (hC : 0 < C) (hN : 0 < N) (h : N ≤ N') :
    rentC (atL P N) C K ≤ rentC (atL P N') C K := by
  have hN' : 0 < N' := lt_of_lt_of_le hN h
  have hR := atL_regular hP hN
  have hR' := atL_regular hP hN'
  have hb := base_mono_N hP (by linarith) hK hN h
  rcases (rentC_nonneg hR hαγ hC hK).eq_or_lt with h0 | hpos
  · rw [← h0]; exact rentC_nonneg hR' hαγ hC hK
  · have hbind := (rentC_pos_iff hR hαγ hC hK).mp hpos
    have hu : 0 < uc P := hP.unitCost_pos
    have hc : computeAt (atL P N) K ≤ computeAt (atL P N') K := by
      have h1γ : 0 < 1 / (1 - P.γ) := one_div_pos.mpr (by linarith [hP.γ_lt_one])
      refine Real.rpow_le_rpow (div_pos (mul_pos hP.γ_pos (bse_pos hR hK)) hu).le ?_ h1γ.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hP.γ_pos.le) hu.le
    have hbind' := lt_of_lt_of_le hbind hc
    unfold rentC
    rw [outC_binding hR hC hK hbind.le, outC_binding hR' hC hK hbind'.le,
      min_eq_right hbind.le, min_eq_right hbind'.le]
    have hCg := (Real.rpow_pos_of_pos hC P.γ).le
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hCg)
      hP.γ_pos.le) _

/-- **The date's levy rate moves the date's hours (PROVED).** At the same
capital and capacity, a higher rate lowers labour, output and every
worker's hours, and never raises rent. -/
theorem levy_moves_hours [DecidableEq J] {K C τ τ' : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h : τ < τ') (h1 : τ' < 1 - E.P.α - E.P.γ) :
    NM E K C τ' < NM E K C τ ∧ YM E K C τ' < YM E K C τ ∧
      (∀ j, 0 < E.e j → hM E K C τ' j < hM E K C τ j) ∧ rentM E K C τ' ≤ rentM E K C τ := by
  obtain ⟨a1, a2, a3⟩ := wage_levy_lowers (mkt_reg H hC h0 (h.trans h1)) h h1 hK
  have b1 : NM E K C τ' < NM E K C τ := a1
  exact ⟨b1, a2, a3, rentC_mono_N H.reg (αγ_lt H) hK hC
    (NM_pos H hK hC (h0.trans h.le) h1) b1.le⟩

/-- **Along dates, at given capital and capacity (PROVED).** Take any paths
of capital, capacity and the levy rate, and raise the rate at date `s` only.
Labour, output and every worker's hours fall at `s`. Every other date's
market is unchanged, by construction, because capital and capacity are held
fixed at every date. In equilibrium the levy moves saving and so later
capital, and later hours move too. -/
theorem dated_levy_moves_its_date [DecidableEq J] {K C τ τ' : ℕ → ℝ} {s : ℕ} (hK : 0 < K s)
    (hC : 0 < C s) (h0 : 0 ≤ τ s) (h : τ s < τ' s) (h1 : τ' s < 1 - E.P.α - E.P.γ)
    (hsame : ∀ t, t ≠ s → τ' t = τ t) :
    (NM E (K s) (C s) (τ' s) < NM E (K s) (C s) (τ s) ∧
      YM E (K s) (C s) (τ' s) < YM E (K s) (C s) (τ s) ∧
      ∀ j, 0 < E.e j → hM E (K s) (C s) (τ' s) j < hM E (K s) (C s) (τ s) j) ∧
    ∀ t, t ≠ s → NM E (K t) (C t) (τ' t) = NM E (K t) (C t) (τ t) ∧
      YM E (K t) (C t) (τ' t) = YM E (K t) (C t) (τ t) ∧
      ∀ j, hM E (K t) (C t) (τ' t) j = hM E (K t) (C t) (τ t) j := by
  obtain ⟨a1, a2, a3, -⟩ := levy_moves_hours H hK hC h0 h h1
  exact ⟨⟨a1, a2, a3⟩, fun t ht => by rw [hsame t ht]; exact ⟨rfl, rfl, fun _ => rfl⟩⟩

/-- **More capacity never lowers labour or output (PROVED).** -/
theorem capacity_mono {K C C' τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h : C ≤ C') (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : NM E K C τ ≤ NM E K C' τ ∧ YM E K C τ ≤ YM E K C' τ := by
  have hC' : 0 < C' := lt_of_lt_of_le hC h
  have hg : 0 < Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - τ) :=
    mul_pos (Real.rpow_pos_of_pos (Th_pos H) _) (sub_pos.mpr h1)
  have hKa := Real.rpow_pos_of_pos hK E.P.α
  have hA := H.reg.A_pos
  have hCg := Real.rpow_pos_of_pos hC E.P.γ
  have hN : NM E K C τ ≤ NM E K C' τ := by
    rw [NM_formula H, NM_formula H]
    refine min_le_min le_rfl (Real.rpow_le_rpow (by positivity) ?_
      (one_div_pos.mpr (sub_pos.mpr (r2_lt H))).le)
    have := Real.rpow_le_rpow hC.le h H.reg.γ_pos.le
    gcongr
  refine ⟨hN, ?_⟩
  have e1 : YM E K C τ = NM E K C τ ^ qx E / (Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - τ)) :=
    YH_eq (mkt_reg H hC h0 h1) hK
  have e2 : YM E K C' τ = NM E K C' τ ^ qx E / (Th E ^ (1 / E.ψ) * (1 - E.P.α - E.P.γ - τ)) :=
    YH_eq (mkt_reg H hC' h0 h1) hK
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (NM_pos H hK hC h0 h1).le hN
    (by linarith [qx_gt H])) hg.le

/-- **NEGATIVE: drop the date's own levy rate.** Hours chosen at another
rate are strictly worse at this date's net wage, for every household that
can work. So one set of hours cannot serve dates with different rates. -/
theorem one_rate_for_all_dates_NEGATIVE [DecidableEq J] {K C τ τ' : ℝ} (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ τ) (h1 : τ < 1 - E.P.α - E.P.γ) (h0' : 0 ≤ τ') (h1' : τ' < 1 - E.P.α - E.P.γ)
    (hne : τ ≠ τ') (j : I) (hj : 0 < E.e j) :
    wM E K C τ' * E.e j * hM E K C τ j - cost E.ψ (E.χ j) (hM E K C τ j)
      < wM E K C τ' * E.e j * hM E K C τ' j - cost E.ψ (E.χ j) (hM E K C τ' j) := by
  have hn : 0 ≤ hM E K C τ j := nK_nonneg (mkt_reg H hC h0 h1) hK j
  obtain ⟨hle, heq⟩ := (market_clears H hK hC h0' h1').1 j (hM E K C τ j) hn
  refine lt_of_le_of_ne hle fun he => ?_
  have hh := heq he
  rcases lt_or_gt_of_ne hne with h | h
  · exact absurd hh ((levy_moves_hours H hK hC h0 h h1').2.2.1 j hj).ne'
  · exact absurd hh ((levy_moves_hours H hK hC h0' h h1).2.2.1 j hj).ne

end Compare

/-! ## The return, resources, and bounds on a box of inputs -/

/-- The strict form of `CompleteLoopHours.branch_ratio`. -/
theorem branch_ratio_lt {c a q r K K' : ℝ} (hc : 0 < c) (hqr : r < q)
    (h : a * q < q - r) (hK : 0 < K) (hKK : K < K') :
    ((c * K' ^ a) ^ (1 / (q - r))) ^ q / K' < ((c * K ^ a) ^ (1 / (q - r))) ^ q / K := by
  have hd : 0 < q - r := by linarith
  have e : ∀ {x : ℝ}, 0 < x → ((c * x ^ a) ^ (1 / (q - r))) ^ q / x
      = c ^ (1 / (q - r) * q) * x ^ (a * (1 / (q - r) * q) - 1) := by
    intro x hx
    have hxa := (Real.rpow_pos_of_pos hx a).le
    rw [← Real.rpow_mul (mul_nonneg hc.le hxa), Real.mul_rpow hc.le hxa, ← Real.rpow_mul hx.le,
      Real.rpow_sub_one hx.ne']
    ring
  rw [e hK, e (hK.trans hKK)]
  refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hK hKK ?_) (Real.rpow_pos_of_pos hc _)
  have : a * (1 / (q - r) * q) = a * q / (q - r) := by ring
  rw [this, sub_neg, div_lt_one hd]
  exact h

section Bounds

variable {E : HEcon I κ J} (H : HReg E)
include H

/-- Output at chosen hours per unit of capital falls strictly with capital. -/
theorem YH_ratio_strict {K K' : ℝ} (hK : 0 < K) (hKK : K < K') : YH E K' / K' < YH E K / K := by
  have hq := qx_gt H
  obtain ⟨hθ0, hθ1⟩ := theta_mem H
  have e : ∀ {x : ℝ}, 0 < x →
      YH E x / x = min (N1 E x ^ qx E / x) (N2 E x ^ qx E / x) / gK E := by
    intro x hx
    rw [YH_eq H hx, min_div_div_right hx.le]
    unfold LN
    rw [min_rpow (N1_pos H hx).le (N2_pos H hx).le (by linarith)]
    ring
  rw [e hK, e (hK.trans hKK)]
  refine div_lt_div_of_pos_right (min_lt_min ?_ ?_) (gK_pos H)
  · refine branch_ratio_lt (mul_pos (gK_pos H) (D1_pos H.reg)) (r1_lt H) ?_ hK hKK
    rw [r1_eq H]
    nlinarith [mul_pos (sub_pos.mpr hθ1) (sub_pos.mpr hq)]
  · refine branch_ratio_lt (mul_pos (gK_pos H) (D2_pos H.reg)) (r2_lt H) ?_ hK hKK
    unfold r2
    nlinarith [mul_pos (sub_pos.mpr H.reg.α_lt_one) (sub_pos.mpr hq), H.reg.γ_pos]

end Bounds

section Box

variable (E : HEcon I κ J) (K C τ : ℝ)

/-- The return on capital: its share of output per unit, and what is left of it. -/
noncomputable def retM : ℝ := E.P.α * YM E K C τ / K + (1 - E.P.δ)

/-- Households' resources net of the cost of work, before compute rent and
any levy on capital: capital income, net pay less the cost of work, and
undepreciated capital. -/
noncomputable def resM : ℝ :=
  E.P.α * YM E K C τ + (netPay E K C τ - workCost E K C τ) + (1 - E.P.δ) * K

end Box

section BoxProps

variable {E : HEcon I κ J} (H : HReg E)
include H

theorem YM_pos {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : 0 < YM E K C τ := YH_pos (mkt_reg H hC h0 h1) hK

/-- Output rises strictly with capital. -/
theorem YM_strictMono {K K' C τ : ℝ} (hK : 0 < K) (h : K < K') (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : YM E K C τ < YM E K' C τ := by
  have H' := mkt_reg H hC h0 h1
  have hK' := hK.trans h
  have hN : LN (mkt E C τ) K < LN (mkt E C τ) K' := by
    refine min_lt_min ?_ ?_
    · refine Real.rpow_lt_rpow (c1_pos H' hK).le ?_ (one_div_pos.mpr (sub_pos.mpr (r1_lt H')))
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK.le h (theta_mem H').1)
        (mul_pos (gK_pos H') (D1_pos H'.reg))
    · refine Real.rpow_lt_rpow (c2_pos H' hK).le ?_ (one_div_pos.mpr (sub_pos.mpr (r2_lt H')))
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hK.le h H'.reg.α_pos)
        (mul_pos (gK_pos H') (D2_pos H'.reg))
  have e1 : YM E K C τ = _ := YH_eq H' hK
  have e2 : YM E K' C τ = _ := YH_eq H' hK'
  rw [e1, e2]
  exact div_lt_div_of_pos_right (Real.rpow_lt_rpow (LN_pos H' hK).le hN
    (by linarith [qx_gt H'])) (gK_pos H')

/-- Net pay less the cost of work is the share `(1-α-γ-τ)/(1+ψ)` of output. -/
theorem netX_eq {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : netPay E K C τ - workCost E K C τ
      = (1 - E.P.α - E.P.γ - τ) * YM E K C τ / (1 + E.ψ) := by
  have := (one_add_psi H).ne'
  rw [workCost_eq H hK hC h0 h1, netPay_eq H hK hC h0 h1]
  field_simp
  ring

/-- **The return falls strictly with capital (PROVED).** -/
theorem retM_strictAnti {K K' C τ : ℝ} (hK : 0 < K) (h : K < K') (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : retM E K' C τ < retM E K C τ := by
  have := mul_lt_mul_of_pos_left (YH_ratio_strict (mkt_reg H hC h0 h1) hK h) H.reg.α_pos
  unfold retM
  rw [mul_div_assoc, mul_div_assoc]
  exact add_lt_add_of_lt_of_le this le_rfl

/-- **Resources net of the cost of work (PROVED)**: positive, and rising
strictly with capital. -/
theorem resM_props {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) :
    resM E K C τ = (E.P.α + (1 - E.P.α - E.P.γ - τ) / (1 + E.ψ)) * YM E K C τ + (1 - E.P.δ) * K ∧
      0 < resM E K C τ ∧ ∀ K', K < K' → resM E K C τ < resM E K' C τ := by
  have hψ := one_add_psi H
  have hc : 0 < E.P.α + (1 - E.P.α - E.P.γ - τ) / (1 + E.ψ) :=
    add_pos H.reg.α_pos (div_pos (sub_pos.mpr h1) hψ)
  have hδ : 0 ≤ 1 - E.P.δ := by linarith [H.reg.δ_le_one]
  have e : ∀ {x : ℝ}, 0 < x → resM E x C τ
      = (E.P.α + (1 - E.P.α - E.P.γ - τ) / (1 + E.ψ)) * YM E x C τ + (1 - E.P.δ) * x := by
    intro x hx
    unfold resM
    rw [netX_eq H hx hC h0 h1]
    ring
  refine ⟨e hK, ?_, fun K' h => ?_⟩
  · rw [e hK]
    have := mul_pos hc (YM_pos H hK hC h0 h1)
    have := mul_nonneg hδ hK.le
    linarith
  · rw [e hK, e (hK.trans h)]
    have := mul_lt_mul_of_pos_left (YM_strictMono H hK h hC h0 h1) hc
    have := mul_le_mul_of_nonneg_left h.le hδ
    linarith

variable [DecidableEq J]

/-- Output never rises with the levy rate. -/
theorem YM_anti_levy {K C τ τ' : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ) (h : τ ≤ τ')
    (h1 : τ' < 1 - E.P.α - E.P.γ) : YM E K C τ' ≤ YM E K C τ := by
  rcases h.eq_or_lt with he | hlt
  · rw [he]
  · exact (levy_moves_hours H hK hC h0 hlt h1).2.1.le

/-- **Output on a box of inputs (PROVED)** lies between its values at two
corners: least capital, least capacity and highest rate, and the opposite. -/
theorem YM_corners {m M Clo Chi τlo τhi K C τ : ℝ} (hm : 0 < m) (hClo : 0 < Clo) (hτlo : 0 ≤ τlo)
    (hτhi : τhi < 1 - E.P.α - E.P.γ) (hK : K ∈ Icc m M) (hC : C ∈ Icc Clo Chi)
    (hτ : τ ∈ Icc τlo τhi) :
    0 < YM E m Clo τhi ∧ YM E m Clo τhi ≤ YM E K C τ ∧ YM E K C τ ≤ YM E M Chi τlo := by
  have hK0 := lt_of_lt_of_le hm hK.1
  have hC0 := lt_of_lt_of_le hClo hC.1
  have hτ0 := hτlo.trans hτ.1
  have hτ1 := lt_of_le_of_lt hτ.2 hτhi
  have monoK : ∀ {x y c t : ℝ}, 0 < x → x ≤ y → 0 < c → 0 ≤ t → t < 1 - E.P.α - E.P.γ →
      YM E x c t ≤ YM E y c t := fun hx hxy hc ht ht1 =>
    YH_mono (mkt_reg H hc ht ht1) hx hxy
  refine ⟨YM_pos H hm hClo (hτ0.trans hτ.2) hτhi, ?_, ?_⟩
  · calc YM E m Clo τhi ≤ YM E m Clo τ := YM_anti_levy H hm hClo hτ0 hτ.2 hτhi
      _ ≤ YM E m C τ := (capacity_mono H hm hClo hC.1 hτ0 hτ1).2
      _ ≤ YM E K C τ := monoK hm hK.1 hC0 hτ0 hτ1
  · have hM := lt_of_lt_of_le hK0 hK.2
    calc YM E K C τ ≤ YM E M C τ := monoK hK0 hK.2 hC0 hτ0 hτ1
      _ ≤ YM E M Chi τ := (capacity_mono H hM hC0 hC.2 hτ0 hτ1).2
      _ ≤ YM E M Chi τlo := YM_anti_levy H hM (lt_of_lt_of_le hC0 hC.2) hτlo hτ.1 hτ1

/-- **The return on a box of inputs (PROVED)** lies between its values at
two corners: most capital, least capacity and highest rate, and the
opposite. -/
theorem retM_corners {m M Clo Chi τlo τhi K C τ : ℝ} (hm : 0 < m) (hClo : 0 < Clo)
    (hτlo : 0 ≤ τlo) (hτhi : τhi < 1 - E.P.α - E.P.γ) (hK : K ∈ Icc m M) (hC : C ∈ Icc Clo Chi)
    (hτ : τ ∈ Icc τlo τhi) :
    0 < retM E M Clo τhi ∧ retM E M Clo τhi ≤ retM E K C τ ∧ retM E K C τ ≤ retM E m Chi τlo := by
  have hK0 := lt_of_lt_of_le hm hK.1
  have hM := lt_of_lt_of_le hK0 hK.2
  have hC0 := lt_of_lt_of_le hClo hC.1
  have hCh := lt_of_lt_of_le hC0 hC.2
  have hτ0 := hτlo.trans hτ.1
  have hτ1 := lt_of_le_of_lt hτ.2 hτhi
  have hδ : 0 ≤ 1 - E.P.δ := by linarith [H.reg.δ_le_one]
  have hα := H.reg.α_pos
  -- at the same capital the return moves with output
  have byY : ∀ {x c c' t t' : ℝ}, 0 < x → YM E x c t ≤ YM E x c' t' →
      retM E x c t ≤ retM E x c' t' := fun hx h =>
    add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hα.le) hx.le) le_rfl
  have anti : ∀ {x y c t : ℝ}, 0 < x → x ≤ y → 0 < c → 0 ≤ t → t < 1 - E.P.α - E.P.γ →
      retM E y c t ≤ retM E x c t := fun hx hxy hc ht ht1 => by
    rcases hxy.eq_or_lt with he | hlt
    · rw [he]
    · exact (retM_strictAnti H hx hlt hc ht ht1).le
  refine ⟨?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg
      (div_pos (mul_pos hα (YM_pos H hM hClo (hτ0.trans hτ.2) hτhi)) hM) hδ
  · calc retM E M Clo τhi ≤ retM E M C τ :=
          byY hM (YM_corners H hM hClo hτ0 hτhi ⟨le_rfl, le_rfl⟩ hC ⟨le_rfl, hτ.2⟩).2.1
      _ ≤ retM E K C τ := anti hK0 hK.2 hC0 hτ0 hτ1
  · calc retM E K C τ ≤ retM E m C τ := anti hm hK.1 hC0 hτ0 hτ1
      _ ≤ retM E m Chi τlo :=
          byY hm (YM_corners H hm hClo hτlo hτhi ⟨le_rfl, le_rfl⟩ hC hτ).2.2

/-- Compute rent is at most compute's share of output, so it is bounded on
the same box. -/
theorem rentM_corners {m M Clo Chi τlo τhi K C τ : ℝ} (hm : 0 < m) (hClo : 0 < Clo)
    (hτlo : 0 ≤ τlo) (hτhi : τhi < 1 - E.P.α - E.P.γ) (hK : K ∈ Icc m M) (hC : C ∈ Icc Clo Chi)
    (hτ : τ ∈ Icc τlo τhi) :
    0 ≤ rentM E K C τ ∧ rentM E K C τ ≤ E.P.γ * YM E K C τ ∧
      E.P.γ * YM E K C τ ≤ E.P.γ * YM E M Chi τlo := by
  have hK0 := lt_of_lt_of_le hm hK.1
  have hC0 := lt_of_lt_of_le hClo hC.1
  have hτ0 := hτlo.trans hτ.1
  have hτ1 := lt_of_le_of_lt hτ.2 hτhi
  have hP := atL_regular H.reg (NM_pos H hK0 hC0 hτ0 hτ1)
  refine ⟨rentC_nonneg hP (αγ_lt H) hC0 hK0, ?_,
    mul_le_mul_of_nonneg_left (YM_corners H hm hClo hτlo hτhi hK hC hτ).2.2 H.reg.γ_pos.le⟩
  rw [YM_eq_outC H hK0 hC0 hτ0 hτ1]
  exact rentC_le hP hC0 hK0

end BoxProps

/-! ## The return with compute rent paid to claims -/

/-- The return on claims when compute rent is paid to them. -/
noncomputable def retR (E : HEcon I κ J) (K C τ : ℝ) : ℝ :=
  (E.P.α * YM E K C τ + rentM E K C τ + (1 - E.P.δ) * K) / K

/-- `(a K^e - u)/K` falls strictly while `g K^e` covers `u`, when `g < a (1 - e)`. -/
theorem net_ratio_lt {a g e u K K' : ℝ} (ha : 0 < a) (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (hag : g < a * (1 - e)) (hK : 0 < K) (hKK : K < K') (hu : u ≤ g * K ^ e) :
    (a * K' ^ e - u) / K' < (a * K ^ e - u) / K := by
  have hK' := hK.trans hKK
  have ht : 0 < K' / K - 1 := by rw [sub_pos, one_lt_div hK]; exact hKK
  have hy := Real.rpow_pos_of_pos hK e
  have hb := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ K' / K - 1) he0 he1
  rw [show 1 + (K' / K - 1) = K' / K by ring] at hb
  have e1 : K' ^ e = K ^ e * (K' / K) ^ e := by
    rw [← Real.mul_rpow hK.le (div_pos hK' hK).le, mul_div_cancel₀ _ hK.ne']
  have h1 : K' ^ e ≤ K ^ e * (1 + e * (K' / K - 1)) := by
    rw [e1]; exact mul_le_mul_of_nonneg_left hb hy.le
  have h2 : u * (K' / K - 1) < a * (1 - e) * K ^ e * (K' / K - 1) := by
    refine mul_lt_mul_of_pos_right (lt_of_le_of_lt hu ?_) ht
    exact mul_lt_mul_of_pos_right hag hy
  have h3 : a * K' ^ e - u < K' / K * (a * K ^ e - u) := by
    have := mul_le_mul_of_nonneg_left h1 ha.le
    nlinarith
  rw [div_lt_div_iff₀ hK' hK]
  have := mul_lt_mul_of_pos_right h3 hK
  calc (a * K' ^ e - u) * K < K' / K * (a * K ^ e - u) * K := this
    _ = (a * K ^ e - u) * K' := by field_simp

section RentReturn

variable {E : HEcon I κ J} (H : HReg E)
include H

omit H in
theorem retR_eq {K C τ : ℝ} (hK : 0 < K) :
    retR E K C τ = retM E K C τ + rentM E K C τ / K := by
  unfold retR retM; field_simp; ring

/-- When capacity binds, output is one power of capital. -/
theorem YM_binding {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) (hb : C ≤ computeAt (atL E.P (NM E K C τ)) K) :
    YM E K C τ = (gK (mkt E C τ) * D2 (atCap E.P C)) ^ (1 / (qx E - r2 E.P) * qx E)
      / gK (mkt E C τ) * K ^ (E.P.α * qx E / (qx E - r2 E.P)) := by
  have H' := mkt_reg H hC h0 h1
  have hN := NM_pos H hK hC h0 h1
  have hg := gK_pos H'
  have hc : 0 < gK (mkt E C τ) * D2 (atCap E.P C) := mul_pos hg (D2_pos H'.reg)
  have hD2 : D2 (atCap E.P C) = E.P.A * C ^ E.P.γ := by
    unfold D2; rw [capTot_atCap (capTot_pos H.reg)]; rfl
  have hY : YM E K C τ = D2 (atCap E.P C) * K ^ E.P.α * NM E K C τ ^ r2 E.P := by
    rw [YM_eq_outC H hK hC h0 h1, outC_binding (atL_regular H.reg hN) hC hK hb, hD2]
    show E.P.A * K ^ E.P.α * NM E K C τ ^ (1 - E.P.α - E.P.γ) * C ^ E.P.γ = _
    unfold r2; ring
  have hcl : NM E K C τ ^ qx E = gK (mkt E C τ) * YM E K C τ := LN_pow H' hK
  have hN2 : NM E K C τ
      = (gK (mkt E C τ) * D2 (atCap E.P C) * K ^ E.P.α) ^ (1 / (qx E - r2 E.P)) := by
    refine (branch_eq (r2_lt H) (mul_pos hc (Real.rpow_pos_of_pos hK _)) hN).mp ?_
    rw [hcl, hY]; ring
  have hKa := (Real.rpow_pos_of_pos hK E.P.α).le
  have e : YM E K C τ = NM E K C τ ^ qx E / gK (mkt E C τ) := by rw [hcl]; field_simp
  rw [e, hN2, ← Real.rpow_mul (mul_nonneg hc.le hKa), Real.mul_rpow hc.le hKa, ← Real.rpow_mul hK.le,
    show E.P.α * (1 / (qx E - r2 E.P) * qx E) = E.P.α * qx E / (qx E - r2 E.P) by ring]
  ring

variable [DecidableEq J]

/-- With slack capacity there is no rent, and the two returns agree. -/
theorem retR_slack {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) (hs : computeAt (atL E.P (NM E K C τ)) K ≤ C) :
    retR E K C τ = retM E K C τ := by
  have : rentM E K C τ = 0 :=
    rentC_slack (atL_regular H.reg (NM_pos H hK hC h0 h1)) (αγ_lt H) hC hK hs
  rw [retR_eq hK, this]; ring

/-- The claim on one side of the switch, where capacity binds at both levels. -/
theorem retR_binding {K K' C τ : ℝ} (hK : 0 < K) (h : K < K') (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) (hb : C ≤ computeAt (atL E.P (NM E K C τ)) K)
    (hb' : C ≤ computeAt (atL E.P (NM E K' C τ)) K') : retR E K' C τ < retR E K C τ := by
  have hK' := hK.trans h
  have hq := qx_gt H
  have hα := H.reg.α_pos
  have hγ := H.reg.γ_pos
  have hag := one_sub_ag_pos H
  have hd : 0 < qx E - r2 E.P := sub_pos.mpr (r2_lt H)
  have H' := mkt_reg H hC h0 h1
  set c := (gK (mkt E C τ) * D2 (atCap E.P C)) ^ (1 / (qx E - r2 E.P) * qx E)
    / gK (mkt E C τ) with hc
  have hcp : 0 < c := div_pos (Real.rpow_pos_of_pos (mul_pos (gK_pos H') (D2_pos H'.reg)) _)
    (gK_pos H')
  set e := E.P.α * qx E / (qx E - r2 E.P) with he
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hd]; unfold r2; nlinarith [H.reg.α_lt_one]
  -- capital income with rent, when capacity binds
  have form : ∀ {x : ℝ}, 0 < x → C ≤ computeAt (atL E.P (NM E x C τ)) x →
      retR E x C τ = ((E.P.α + E.P.γ) * c * x ^ e - uc E.P * C) / x + (1 - E.P.δ) ∧
        uc E.P * C ≤ E.P.γ * c * x ^ e := by
    intro x hx hbx
    have hY : YM E x C τ = c * x ^ e := YM_binding H hx hC h0 h1 hbx
    have hP := atL_regular H.reg (NM_pos H hx hC h0 h1)
    have hr : rentM E x C τ = E.P.γ * YM E x C τ - uc E.P * C := by
      rw [YM_eq_outC H hx hC h0 h1]
      show E.P.γ * _ - uc E.P * min (computeAt (atL E.P (NM E x C τ)) x) C = _
      rw [min_eq_right hbx]
    have hr0 : 0 ≤ rentM E x C τ := rentC_nonneg hP (αγ_lt H) hC hx
    refine ⟨?_, ?_⟩
    · unfold retR; rw [hr, hY]; field_simp; ring
    · rw [hr, hY] at hr0; linarith
  obtain ⟨f1, g1⟩ := form hK hb
  obtain ⟨f2, -⟩ := form hK' hb'
  rw [f1, f2]
  have hgap : E.P.γ * c < (E.P.α + E.P.γ) * c * (1 - e) := by
    have h2 : E.P.γ < (E.P.α + E.P.γ) * (1 - e) := by
      have h3 : (E.P.α + E.P.γ) * (1 - e) - E.P.γ
          = E.P.α * (qx E - 1) * (1 - E.P.α - E.P.γ) / (qx E - r2 E.P) := by
        rw [he]; field_simp; unfold r2; ring
      have := div_pos (mul_pos (mul_pos hα (sub_pos.mpr hq)) hag) hd
      linarith
    nlinarith
  have := net_ratio_lt (mul_pos (add_pos hα hγ) hcp) (div_pos (mul_pos hα (by linarith)) hd).le he1
    hgap hK h g1
  linarith

/-- **The return with rent paid to claims falls strictly with capital
(PROVED)**, also across the level at which capacity starts to bind. -/
theorem retR_strictAnti {K K' C τ : ℝ} (hK : 0 < K) (h : K < K') (hC : 0 < C) (h0 : 0 ≤ τ)
    (h1 : τ < 1 - E.P.α - E.P.γ) : retR E K' C τ < retR E K C τ := by
  have hK' := hK.trans h
  set D : ℝ → ℝ := fun x => computeAt (atL E.P (NM E x C τ)) x with hD
  have hDc : ContinuousOn D (Icc K K') := by
    have hin : ContinuousOn (fun x : ℝ => ((x, C, τ) : ℝ × ℝ × ℝ)) (Icc K K') := by fun_prop
    have hm : MapsTo (fun x : ℝ => ((x, C, τ) : ℝ × ℝ × ℝ)) (Icc K K') (Dom E) :=
      fun x hx => ⟨lt_of_lt_of_le hK hx.1, hC, h0, h1⟩
    have hc := (compute_contOn H).comp hin hm
    simpa only [Function.comp_def] using hc
  have hmono : D K ≤ D K' := by
    have hN := NM_pos H hK hC h0 h1
    have hNN : NM E K C τ ≤ NM E K' C τ := LN_mono (mkt_reg H hC h0 h1) hK h.le
    have hu : 0 < uc E.P := H.reg.unitCost_pos
    have h1γ : 0 < 1 / (1 - E.P.γ) := one_div_pos.mpr (by linarith [H.reg.γ_lt_one])
    have hb : bse (atL E.P (NM E K C τ)) K ≤ bse (atL E.P (NM E K' C τ)) K' :=
      (base_mono_N H.reg (one_sub_ag_pos H).le hK hN hNN).trans
        (bse_mono (atL_regular H.reg (hN.trans_le hNN)) hK h.le)
    refine Real.rpow_le_rpow (div_pos (mul_pos H.reg.γ_pos
      (bse_pos (atL_regular H.reg hN) hK)) hu).le ?_ h1γ.le
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb H.reg.γ_pos.le) hu.le
  have slack : ∀ {x y : ℝ}, 0 < x → x < y → D x ≤ C → D y ≤ C → retR E y C τ < retR E x C τ :=
    fun hx hxy s1 s2 => by
      rw [retR_slack H hx hC h0 h1 s1, retR_slack H (hx.trans hxy) hC h0 h1 s2]
      exact retM_strictAnti H hx hxy hC h0 h1
  rcases le_total C (D K) with hb | hs
  · exact retR_binding H hK h hC h0 h1 hb (hb.trans hmono)
  · rcases le_total (D K') C with hs' | hb'
    · exact slack hK h hs hs'
    · obtain ⟨x, hx, hxC⟩ := intermediate_value_Icc h.le hDc ⟨hs, hb'⟩
      have hx0 := lt_of_lt_of_le hK hx.1
      have a1 : retR E x C τ ≤ retR E K C τ := by
        rcases hx.1.eq_or_lt with he | hlt
        · rw [he]
        · exact (slack hK hlt hs hxC.le).le
      have a2 : retR E K' C τ ≤ retR E x C τ := by
        rcases hx.2.eq_or_lt with he | hlt
        · rw [he]
        · exact (retR_binding H hx0 hlt hC h0 h1 hxC.ge hb').le
      rcases hx.1.eq_or_lt with he | hlt
      · rw [he]; exact retR_binding H hx0 (he ▸ h) hC h0 h1 hxC.ge hb'
      · exact a2.trans_lt (slack hK hlt hs hxC.le)

/-- **Bounds on the return with rent (PROVED)** for every capital, capacity
and levy rate in a box. -/
theorem retR_bounds {m M Clo Chi τlo τhi K C τ : ℝ} (hm : 0 < m) (hClo : 0 < Clo)
    (hτlo : 0 ≤ τlo) (hτhi : τhi < 1 - E.P.α - E.P.γ) (hK : K ∈ Icc m M) (hC : C ∈ Icc Clo Chi)
    (hτ : τ ∈ Icc τlo τhi) :
    0 < retM E M Clo τhi ∧ retM E M Clo τhi ≤ retR E K C τ ∧
      retR E K C τ ≤ (E.P.α + E.P.γ) * YM E m Chi τlo / m + (1 - E.P.δ) := by
  have hK0 := lt_of_lt_of_le hm hK.1
  obtain ⟨h1, h2, h3⟩ := retM_corners H hm hClo hτlo hτhi hK hC hτ
  have hC0 := lt_of_lt_of_le hClo hC.1
  have hτ0 := hτlo.trans hτ.1
  have hτ1 := lt_of_le_of_lt hτ.2 hτhi
  obtain ⟨r0, r1, -⟩ := rentM_corners H hm hClo hτlo hτhi hK hC hτ
  have e := retR_eq (E := E) (C := C) (τ := τ) hK0
  refine ⟨h1, ?_, ?_⟩
  · rw [e]; linarith [div_nonneg r0 hK0.le]
  · have a1 : rentM E K C τ / K ≤ E.P.γ * (YM E K C τ / K) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right r1 hK0.le
    have a2 : YM E K C τ / K ≤ YM E m Chi τlo / m := by
      have b1 : YM E K C τ / K ≤ YM E m C τ / m := YH_ratio_anti (mkt_reg H hC0 hτ0 hτ1) hm hK.1
      exact b1.trans (div_le_div_of_nonneg_right
        (YM_corners H (M := m) hm hClo hτlo hτhi ⟨le_rfl, le_rfl⟩ hC hτ).2.2 hm.le)
    have a3 := mul_le_mul_of_nonneg_left a2 H.reg.γ_pos.le
    have a4 : retM E m Chi τlo = E.P.α * YM E m Chi τlo / m + (1 - E.P.δ) := rfl
    rw [e]
    have : (E.P.α + E.P.γ) * YM E m Chi τlo / m
        = E.P.α * YM E m Chi τlo / m + E.P.γ * (YM E m Chi τlo / m) := by ring
    linarith

end RentReturn

/-! ## Witness -/

/-- The economy of `CompleteLoopHours.witH`: an owner who cannot work and two
workers with efficiency `1` and `2`. Its levy path plays no part here. -/
noncomputable def witM : HEcon (Fin 3) (Fin 1) (Fin 1) :=
  witH 0 fun _ => InstitutionalAccessControl.Disturbance.none

theorem witM_reg : HReg witM := witH_reg _ _

theorem witP_D1 : D1 witP = 12 := by
  unfold D1 uc JointComputeFactorChoice.unitCost
  norm_num [witP]

/-- At capital one, labour `b` clears when `b²` is `2/3 (1/4 - τ)` times output. -/
theorem witM_point {C τ b y : ℝ} (hC : 0 < C) (hb : 0 < b) (h0 : 0 ≤ τ) (h1 : τ < 1 / 4)
    (hy : min (12 * b ^ (1 / 2 : ℝ)) (12 * C ^ (1 / 2 : ℝ) * b ^ (1 / 4 : ℝ)) = y)
    (hc : b ^ 2 = 2 / 3 * (1 / 4 - τ) * y) : NM witM 1 C τ = b ∧ YM witM 1 C τ = y := by
  have hroom : τ < 1 - witM.P.α - witM.P.γ := by
    show τ < 1 - witP.α - witP.γ
    norm_num [witP]; linarith
  have H' := mkt_reg witM_reg hC h0 hroom
  have hD2 : D2 (atCap witP C) = 12 * C ^ (1 / 2 : ℝ) := by
    unfold D2; rw [capTot_atCap (capTot_pos witP_regular)]; rfl
  have hout : outR (atL (atCap witP C) b) 1 = y := by
    rw [outR_atL (atCap_regular witP_regular hC) one_pos hb, hD2,
      show D1 (atCap witP C) = 12 from witP_D1,
      show theta (atCap witP C) = 1 / 2 by norm_num [theta, atCap, witP],
      show r1 (atCap witP C) = 1 / 2 by norm_num [r1, atCap, witP],
      show r2 (atCap witP C) = 1 / 4 by norm_num [r2, atCap, witP],
      Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    exact hy
  have hg : gK (mkt witM C τ) = 2 / 3 * (1 / 4 - τ) := by
    unfold gK
    rw [show Th (mkt witM C τ) = 2 / 3 from witH_Th 0 fun _ =>
        InstitutionalAccessControl.Disturbance.none,
      show nu (mkt witM C τ) = 1 / 4 - τ by
        show 1 - witP.α - witP.γ - τ = _
        norm_num [witP],
      show (mkt witM C τ).ψ = 1 from rfl]
    norm_num
  have hN : b = LN (mkt witM C τ) 1 := by
    refine (clear_iff H' one_pos hb).mp ?_
    show b ^ qx (mkt witM C τ) = gK (mkt witM C τ) * outR (atL (atCap witP C) b) 1
    rw [hg, hout, show qx (mkt witM C τ) = (2 : ℕ) by norm_num [qx, mkt, witM, witH],
      Real.rpow_natCast]
    exact hc
  refine ⟨hN.symm, ?_⟩
  show outR (atL (atCap witP C) (LN (mkt witM C τ) 1)) 1 = y
  rw [← hN]
  exact hout

/-- Compute demand at capital one and labour `b`. -/
theorem witM_compute {b : ℝ} (hb : 0 < b) : computeAt (atL witP b) 1 = b ^ (1 / 2 : ℝ) := by
  have h : computeAt (atL witP b) 1
      = (1 / 2 * (12 * (1 : ℝ) ^ (1 / 4 : ℝ) * b ^ (1 - 1 / 4 - 1 / 2 : ℝ)) / uc witP)
        ^ (1 / (1 - 1 / 2) : ℝ) := rfl
  have hu : uc witP = 6 := by norm_num [uc, JointComputeFactorChoice.unitCost, witP]
  rw [h, hu, Real.one_rpow, show 1 / 2 * (12 * 1 * b ^ (1 - 1 / 4 - 1 / 2 : ℝ)) / 6
    = b ^ (1 / 4 : ℝ) by norm_num; ring_nf, ← Real.rpow_mul hb.le]
  norm_num

/-- **Witness (PROVED, non-vacuity).** One economy at capital one.
- Capacity `16`, levy rate `1/8`: capacity is slack, labour is `1`, output
  `12` and rent zero.
- Capacity `1/128`, the same rate: capacity binds, labour is `1/4`, output
  `3/4` and rent `21/64`.
- Capacity `16`, levy rate `15/64`: labour is `1/4` and output `6`.
At each point `MarketProps` holds, and the workers' hours are `1/5` and `2/5`
of labour. -/
theorem market_witness :
    (MarketProps witM 1 16 (1 / 8) ∧ NM witM 1 16 (1 / 8) = 1 ∧ YM witM 1 16 (1 / 8) = 12 ∧
      rentM witM 1 16 (1 / 8) = 0) ∧
    (MarketProps witM 1 (1 / 128) (1 / 8) ∧ NM witM 1 (1 / 128) (1 / 8) = 1 / 4 ∧
      YM witM 1 (1 / 128) (1 / 8) = 3 / 4 ∧ rentM witM 1 (1 / 128) (1 / 8) = 21 / 64) ∧
    (MarketProps witM 1 16 (15 / 64) ∧ NM witM 1 16 (15 / 64) = 1 / 4 ∧
      YM witM 1 16 (15 / 64) = 6) ∧
    (hM witM 1 16 (1 / 8) 1 = 1 / 5 ∧ hM witM 1 16 (1 / 8) 2 = 2 / 5 ∧
      hM witM 1 16 (15 / 64) 1 = 1 / 20 ∧ hM witM 1 16 (15 / 64) 2 = 1 / 10) := by
  have hroom : 1 - witM.P.α - witM.P.γ = 1 / 4 := by
    show 1 - witP.α - witP.γ = 1 / 4
    norm_num [witP]
  have hq : ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h16 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hqq : ((1 / 4 : ℝ)) ^ (1 / 4 : ℝ) = (1 / 2) ^ (1 / 2 : ℝ) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hb : ((1 / 128 : ℝ)) ^ (1 / 2 : ℝ) * (1 / 4) ^ (1 / 4 : ℝ) = 1 / 16 := by
    rw [hqq, ← Real.mul_rpow (by norm_num) (by norm_num),
      show (1 / 128 * (1 / 2) : ℝ) = (1 / 16) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hhalf : (1 / 2 : ℝ) ≤ (1 / 4) ^ (1 / 4 : ℝ) := by
    rw [hqq]
    calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨n1, y1⟩ := witM_point (C := 16) (τ := 1 / 8) (b := 1) (y := 12) (by norm_num) one_pos
    (by norm_num) (by norm_num) (by rw [h16]; norm_num) (by norm_num)
  obtain ⟨n2, y2⟩ := witM_point (C := 1 / 128) (τ := 1 / 8) (b := 1 / 4) (y := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hq, mul_assoc, hb]; norm_num) (by norm_num)
  obtain ⟨n3, y3⟩ := witM_point (C := 16) (τ := 15 / 64) (b := 1 / 4) (y := 6) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [h16, hq, min_eq_left (by linarith)]; norm_num) (by norm_num)
  have hu : uc witP = 6 := by norm_num [uc, JointComputeFactorChoice.unitCost, witP]
  have hrent : ∀ {C τ : ℝ}, 0 < C → 0 ≤ τ → τ < 1 / 4 → rentM witM 1 C τ
      = 1 / 2 * YM witM 1 C τ - 6 * min (computeAt (atL witP (NM witM 1 C τ)) 1) C := by
    intro C τ hC h0 h1
    rw [YM_eq_outC witM_reg one_pos hC h0 (hroom ▸ h1), ← hu]
    rfl
  have hhours : ∀ {C τ : ℝ}, 0 < C → 0 ≤ τ → τ < 1 / 4 →
      hM witM 1 C τ 1 = 1 / 5 * NM witM 1 C τ ∧ hM witM 1 C τ 2 = 2 / 5 * NM witM 1 C τ := by
    intro C τ hC h0 h1
    have H' := mkt_reg witM_reg hC h0 (hroom ▸ h1)
    have a1 : 1 * hM witM 1 C τ 1 = ell witM 1 * NM witM 1 C τ := ehours_share H' one_pos 1
    have a2 : 2 * hM witM 1 C τ 2 = ell witM 2 * NM witM 1 C τ := ehours_share H' one_pos 2
    have e1 : ell witM 1 = 1 / 5 := by unfold witM; rw [witH_ell]; rfl
    have e2 : ell witM 2 = 4 / 5 := by unfold witM; rw [witH_ell]; rfl
    rw [e1] at a1
    rw [e2] at a2
    constructor <;> linarith
  have mp : ∀ {C τ : ℝ}, 0 < C → 0 ≤ τ → τ < 1 / 4 → MarketProps witM 1 C τ :=
    fun hC h0 h1 => market_clears witM_reg one_pos hC h0 (hroom ▸ h1)
  refine ⟨⟨mp (by norm_num) (by norm_num) (by norm_num), n1, y1, ?_⟩,
    ⟨mp (by norm_num) (by norm_num) (by norm_num), n2, y2, ?_⟩,
    ⟨mp (by norm_num) (by norm_num) (by norm_num), n3, y3⟩, ?_, ?_, ?_, ?_⟩
  · rw [hrent (by norm_num) (by norm_num) (by norm_num), n1, y1, witM_compute one_pos,
      Real.one_rpow]
    norm_num
  · rw [hrent (by norm_num) (by norm_num) (by norm_num), n2, y2, witM_compute (by norm_num), hq]
    norm_num
  · rw [(hhours (by norm_num) (by norm_num) (by norm_num)).1, n1]; norm_num
  · rw [(hhours (by norm_num) (by norm_num) (by norm_num)).2, n1]; norm_num
  · rw [(hhours (by norm_num) (by norm_num) (by norm_num)).1, n3]; norm_num
  · rw [(hhours (by norm_num) (by norm_num) (by norm_num)).2, n3]; norm_num

end CompleteLoopHoursMarket

#print axioms CompleteLoopHoursMarket.mkt_reg
#print axioms CompleteLoopHoursMarket.αγ_lt
#print axioms CompleteLoopHoursMarket.NM_pos
#print axioms CompleteLoopHoursMarket.YM_eq_outC
#print axioms CompleteLoopHoursMarket.rentM_eq_rent
#print axioms CompleteLoopHoursMarket.netPay_eq
#print axioms CompleteLoopHoursMarket.workCost_eq
#print axioms CompleteLoopHoursMarket.market_clears
#print axioms CompleteLoopHoursMarket.split_room
#print axioms CompleteLoopHoursMarket.NM_formula
#print axioms CompleteLoopHoursMarket.NM_contOn
#print axioms CompleteLoopHoursMarket.NM_ne
#print axioms CompleteLoopHoursMarket.YM_contOn
#print axioms CompleteLoopHoursMarket.wM_contOn
#print axioms CompleteLoopHoursMarket.hM_contOn
#print axioms CompleteLoopHoursMarket.netPay_contOn
#print axioms CompleteLoopHoursMarket.workCost_contOn
#print axioms CompleteLoopHoursMarket.compute_contOn
#print axioms CompleteLoopHoursMarket.rentM_contOn
#print axioms CompleteLoopHoursMarket.base_mono_N
#print axioms CompleteLoopHoursMarket.rentC_mono_N
#print axioms CompleteLoopHoursMarket.levy_moves_hours
#print axioms CompleteLoopHoursMarket.dated_levy_moves_its_date
#print axioms CompleteLoopHoursMarket.capacity_mono
#print axioms CompleteLoopHoursMarket.one_rate_for_all_dates_NEGATIVE
#print axioms CompleteLoopHoursMarket.branch_ratio_lt
#print axioms CompleteLoopHoursMarket.YH_ratio_strict
#print axioms CompleteLoopHoursMarket.YM_pos
#print axioms CompleteLoopHoursMarket.YM_strictMono
#print axioms CompleteLoopHoursMarket.netX_eq
#print axioms CompleteLoopHoursMarket.retM_strictAnti
#print axioms CompleteLoopHoursMarket.resM_props
#print axioms CompleteLoopHoursMarket.YM_anti_levy
#print axioms CompleteLoopHoursMarket.YM_corners
#print axioms CompleteLoopHoursMarket.retM_corners
#print axioms CompleteLoopHoursMarket.rentM_corners
#print axioms CompleteLoopHoursMarket.net_ratio_lt
#print axioms CompleteLoopHoursMarket.retR_eq
#print axioms CompleteLoopHoursMarket.YM_binding
#print axioms CompleteLoopHoursMarket.retR_slack
#print axioms CompleteLoopHoursMarket.retR_binding
#print axioms CompleteLoopHoursMarket.retR_strictAnti
#print axioms CompleteLoopHoursMarket.retR_bounds
#print axioms CompleteLoopHoursMarket.witM_reg
#print axioms CompleteLoopHoursMarket.witP_D1
#print axioms CompleteLoopHoursMarket.witM_point
#print axioms CompleteLoopHoursMarket.witM_compute
#print axioms CompleteLoopHoursMarket.market_witness
