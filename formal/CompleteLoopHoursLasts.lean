/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopHoursScarce
import CompleteLoopVoteTreeRange

/-!
# What keeps compute scarce when the levy lowers hours

**Status: PROVED.**

A vote on who pays the levy has one best split per household when compute is
scarce (`CompleteLoopHoursScarce`), and can jump when it is not. This file gives
the condition on primitives that keeps compute scarce from one date to the next,
and the one-date facts behind it. `CompleteLoopHoursVoteTree` uses them.

## Results

- `YM_low`, `rentM_low` (**PROVED**): while compute is scarce, output at a levy
  on wages is output under the heaviest levy a vote can pass, times a number
  `phi` that depends on the levy alone. So the split can be read off one
  production function.
- `low_D`, `low_scale` (**PROVED**): that function's demand for compute is the
  economy's own demand under the heaviest levy, and it scales with a power `eD`
  of capital, which is below one.
- `Wears`: the condition. Compute wears out fast enough next to capital, given
  patience, the shares and the size of the levy.
- `claims_hold` (**PROVED**): under `Wears`, one household's saving condition
  already stops total claims from falling so far that old compute is more than
  is demanded.

## Limits

- `Wears` is sufficient. Whether it is close to necessary is not shown. That it
  cannot be dropped is `CompleteLoopHoursVoteTight.no_wear_NEGATIVE`.
- Households do not work less when they are richer, as in `CompleteLoopHours`.
- All households have the same `ψ`, the response of hours to pay.

## Label

**PROVED**, with these limits. It holds at yearly numbers:
`CompleteLoopHoursVoteTight.yearS_wears`, where compute loses a third a year and
capital 8%.
-/

namespace CompleteLoopHoursLasts

open Finset Filter Topology
open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction CompleteLoopRationed
  CompleteLoopOneChain CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteEconomy CompleteLoopVoteMarket
  CompleteLoopVoteTreeRange
open CompleteLoopVoteHours (hoursMkt hoursMkt_reg G0 s1 s2 G0_pos q1_pos q2_pos)
open CompleteLoopHoursVote (split_dom)
open CompleteLoopHoursScarce (demS pw pw_pos demS_eq demS_mono demS_scale binds_of_le)
open CompleteLoopJoins (theta)

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-! ## One technology for every split -/

/-- Labour's share of output. -/
def Ls (E : HEcon I κ J) : ℝ := 1 - E.P.α - E.P.γ

/-- The economy in which work is as costly as if wages bore the levy `τ`. -/
noncomputable def shrink (E : HEcon I κ J) (τ : ℝ) : HEcon I κ J :=
  { E with χ := fun j => E.χ j * (Ls E / (Ls E - τ)), τ := 0 }

/-- **Production under the heaviest levy on wages** that a vote can pass.
Labour's share is left whole here. The levy and the cost of work come off it
where incomes are read. -/
noncomputable def low (E : HEcon I κ J) (τ : ℝ) : Mkt := { hoursMkt (shrink E τ) with ω := Ls E }

/-- Output at the wage levy `τ`, over output at the heaviest levy `τb`. -/
noncomputable def phi (E : HEcon I κ J) (τb τ : ℝ) : ℝ := ((Ls E - τ) / (Ls E - τb)) ^ pw E

/-- The power of capital in the demand for compute. -/
noncomputable def eD (E : HEcon I κ J) : ℝ := theta E.P * qx E / (qx E - r1 E.P)

section Tech

variable {E : HEcon I κ J} (H : HReg E) {τb : ℝ} (h0 : 0 ≤ τb) (h1 : τb < Ls E)
include H h0 h1

omit h0 in
theorem gap_pos : 0 < Ls E - τb ∧ 0 < Ls E :=
  ⟨by linarith, one_sub_ag_pos H⟩

omit h0 in
theorem shrink_reg : HReg (shrink E τb) :=
  { H with
    χ_pos := fun j => mul_pos (H.χ_pos j) (div_pos (gap_pos H h1).2 (gap_pos H h1).1)
    τ_nonneg := le_rfl
    wage_room := by show (0 : ℝ) < 1 - E.P.α - E.P.γ; exact one_sub_ag_pos H }

omit h0 in
theorem low_reg : MktReg (low E τb) :=
  { hoursMkt_reg (shrink_reg H h1) with
    ω_pos := one_sub_ag_pos H
    shares := by show E.P.α + E.P.γ + (1 - E.P.α - E.P.γ) ≤ 1; linarith }

omit h0 in
theorem low_top [DecidableEq I] : TopReg (low E τb) :=
  { hoursMkt_top (shrink_reg H h1) with }

omit h0 in
/-- Clearing with dearer work is clearing under the levy. -/
theorem G0_shrink : G0 (shrink E τb) = Th E ^ (1 / E.ψ) * (Ls E - τb) := by
  obtain ⟨hg, hL⟩ := gap_pos H h1
  have hψ := H.ψ_pos
  have hr : 0 < Ls E / (Ls E - τb) := div_pos hL hg
  have hT : Th (shrink E τb) = Th E * (Ls E / (Ls E - τb)) ^ (-E.ψ) := by
    unfold Th
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    show E.e j * (E.e j / (E.χ j * (Ls E / (Ls E - τb)))) ^ E.ψ
      = E.e j * (E.e j / E.χ j) ^ E.ψ * _
    rw [← div_div, Real.div_rpow (div_nonneg (H.e_nonneg j) (H.χ_pos j).le) hr.le,
      Real.rpow_neg hr.le]
    ring
  show Th (shrink E τb) ^ (1 / E.ψ) * Ls E = _
  rw [hT, Real.mul_rpow (Th_pos H).le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le,
    show -E.ψ * (1 / E.ψ) = -1 by field_simp, Real.rpow_neg_one]
  field_simp

/-- The demand for compute is the one of `demS`. -/
theorem low_D {K : ℝ} (hK : 0 < K) : (low E τb).D K = demS E K τb := by
  have hS := shrink_reg H h1
  have hG := G0_shrink H h1
  have hG0 := G0_pos hS
  have hN := CompleteLoopVoteHours.n1_pos hS hK
  have ht := CompleteLoopVoteHours.top_eq hS hK
  rw [demS_eq H hK h0 h1]
  show E.P.γ * (s1 (shrink E τb) * K ^ (theta E.P * (qx E / (qx E - r1 E.P)))) / uc E.P = _
  have ht' : s1 (shrink E τb) * K ^ (theta E.P * (qx E / (qx E - r1 E.P)))
      = D1 E.P * K ^ theta E.P * N1 { E with τ := τb } K ^ r1 E.P := by
    have e2 : N1 { E with τ := τb } K
        = (G0 (shrink E τb) * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P)) := by
      rw [hG]; rfl
    have hN' := N1_pos (CompleteLoopHoursScarce.withTau_reg H h0 h1) hK
    have h3 := (branch_eq (r1_lt H) (c1_pos (CompleteLoopHoursScarce.withTau_reg H h0 h1) hK) hN').mpr rfl
    have hgK : gK { E with τ := τb } = G0 (shrink E τb) := by rw [hG]; rfl
    refine Eq.trans ht.symm ?_
    show ((G0 (shrink E τb) * D1 E.P * K ^ theta E.P) ^ (1 / (qx E - r1 E.P))) ^ qx E
      / G0 (shrink E τb) = _
    rw [← e2, div_eq_iff hG0.ne', h3, hgK]
    ring
  rw [ht']; ring

omit h0 in
theorem phi_facts {τ : ℝ} (ht0 : 0 ≤ τ) (ht : τ ≤ τb) :
    1 ≤ phi E τb τ ∧ phi E τb τ ≤ phi E τb 0 ∧ 0 < phi E τb τ := by
  obtain ⟨hg, hL⟩ := gap_pos H h1
  have hp := pw_pos H
  have h2 : 1 ≤ (Ls E - τ) / (Ls E - τb) := by rw [le_div_iff₀ hg]; linarith
  have h3 := Real.one_le_rpow h2 hp.le
  exact ⟨h3, Real.rpow_le_rpow (by linarith) (div_le_div_of_nonneg_right (by linarith) hg.le) hp.le,
    by unfold phi; linarith⟩

omit h0 h1 in
theorem phi_cont : Continuous (phi E τb) := by
  unfold phi
  exact ((continuous_const.sub continuous_id).div_const _).rpow_const
    fun _ => Or.inr (pw_pos H).le

/-- **One technology for every split (PROVED).** While capacity is at most the
demand under the heaviest levy on wages, output on the cleared labour market
is the output there times `phi`, whatever part of the levy wages bear. -/
theorem YM_low {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (hD : C ≤ (low E τb).D K) (ht0 : 0 ≤ τ)
    (ht : τ ≤ τb) : YM E K C τ = phi E τb τ * (low E τb).Y C K := by
  obtain ⟨hg, hL⟩ := gap_pos H h1
  have hS := shrink_reg H h1
  have hG := G0_shrink H h1
  have h1' : τ < 1 - E.P.α - E.P.γ := ht.trans_lt h1
  have hb := binds_of_le H hK hC ht0 h1' (hD.trans ((low_D H h0 h1 hK).le.trans
    (demS_mono H hK le_rfl ht0 ht h1)))
  have hT := Real.rpow_pos_of_pos (Th_pos H) (1 / E.ψ)
  have hd := q2_pos H
  have hA := H.reg.A_pos
  have hCγ := Real.rpow_pos_of_pos hC E.P.γ
  have hD2 : D2 (atCap E.P C) = E.P.A * C ^ E.P.γ := by
    unfold D2; rw [capTot_atCap (capTot_pos H.reg)]; rfl
  have hν : 0 < Ls E - τ := by linarith
  rw [(low_reg H h1).Y_binding hC hK hD, YM_binding H hK hC ht0 h1' hb, hD2,
    show gK (mkt E C τ) = Th E ^ (1 / E.ψ) * (Ls E - τ) from rfl]
  show _ = phi E τb τ * (s2 (shrink E τb) * K ^ (E.P.α * (qx E / (qx E - r2 E.P)))
    * C ^ (E.P.γ * (qx E / (qx E - r2 E.P))))
  have e2 : s2 (shrink E τb) = (G0 (shrink E τb))⁻¹
      * (G0 (shrink E τb) * E.P.A) ^ (qx E / (qx E - r2 E.P)) := rfl
  rw [e2, hG]
  set T := Th E ^ (1 / E.ψ)
  set w := qx E / (qx E - r2 E.P) with hw
  have hpw : w = pw E + 1 := by rw [hw]; unfold pw; field_simp; ring
  rw [show 1 / (qx E - r2 E.P) * qx E = w by rw [hw]; ring,
    show E.P.α * qx E / (qx E - r2 E.P) = E.P.α * w by rw [hw]; ring,
    show T * (Ls E - τ) * (E.P.A * C ^ E.P.γ) = (T * E.P.A) * ((Ls E - τ) * C ^ E.P.γ) by ring,
    show T * (Ls E - τb) * E.P.A = (T * E.P.A) * (Ls E - τb) by ring,
    Real.mul_rpow (mul_pos hT hA).le (mul_pos hν hCγ).le, Real.mul_rpow hν.le hCγ.le,
    Real.mul_rpow (mul_pos hT hA).le hg.le, ← Real.rpow_mul hC.le]
  unfold phi
  rw [Real.div_rpow hν.le hg.le, hpw, Real.rpow_add_one hν.ne', Real.rpow_add_one hg.ne']
  have := (Real.rpow_pos_of_pos hg (pw E)).ne'
  field_simp

/-- Compute rent, in the same way. -/
theorem rentM_low {K C τ : ℝ} (hK : 0 < K) (hC : 0 < C) (hD : C ≤ (low E τb).D K) (ht0 : 0 ≤ τ)
    (ht : τ ≤ τb) : rentM E K C τ = E.P.γ * (phi E τb τ * (low E τb).Y C K)
      - uc E.P * min ((low E τb).D K) C := by
  have h1' : τ < 1 - E.P.α - E.P.γ := ht.trans_lt h1
  have hb := binds_of_le H hK hC ht0 h1' (hD.trans ((low_D H h0 h1 hK).le.trans
    (demS_mono H hK le_rfl ht0 ht h1)))
  rw [← YM_low H h0 h1 hK hC hD ht0 ht, YM_eq_outC H hK hC ht0 h1', min_eq_right hD]
  show E.P.γ * _ - uc E.P * min (computeAt (atL E.P (NM E K C τ)) K) C = _
  rw [min_eq_right hb]

theorem low_scale {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    (low E τb).D (t * K) = t ^ eD E * (low E τb).D K := by
  rw [low_D H h0 h1 (mul_pos ht hK), low_D H h0 h1 hK, demS_scale H hK ht h0 h1]; rfl

end Tech

/-! ## What keeps compute scarce -/

/-- **Compute wears out fast enough next to capital.** `t` is a part of
capital whose demand for compute is at least what is left of old capacity,
and `g0` bounds how much a household cuts its consumption growth at the
least return `1 - δ`. All of it is about primitives. -/
structure Wears (E : HEcon I κ J) (dc zb τb t g0 : ℝ) : Prop where
  t_pos : 0 < t
  g0_pos : 0 < g0
  wear : 1 - dc ≤ t ^ eD E
  grow : ∀ j, 1 ≤ (E.P.β j * (1 - E.P.δ)) ^ (1 / E.σ j) * g0
  capital : t * (1 + g0 * (1 - E.P.δ)) ≤ 1 - E.P.δ
  claims : g0 * (phi E τb 0 * (1 - dc)) * (E.P.α + E.P.γ) ≤ E.P.α - zb
  work : g0 * (phi E τb 0 * (1 - dc)) * Ls E ≤ Ls E - τb

/-- **A household cannot let its claims fall that far (PROVED).** One household
brings in `x` and carries out `a`, where `a / x` is at most `K' / K`. It gives
up at most `g0` times what it has at a next date. Then total claims do not
fall below `t K`, unless next date's output is high. -/
theorem claims_hold {E : HEcon I κ J} {dc zb τb t g0 : ℝ} (W : Wears E dc zb τb t g0)
    {K K' x a l R R' w w' om Y Y' : ℝ} (hK : 0 < K) (hx : 0 < x)
    (hl : 0 ≤ l) (hom : 0 ≤ om) (hY : 0 < Y) (hax : a * K ≤ x * K')
    (hR : (E.P.α - zb) * Y + (1 - E.P.δ) * K ≤ R * K) (hw : om * ((Ls E - τb) * Y) ≤ w)
    (hR' : R' * K' ≤ (E.P.α + E.P.γ) * Y' + (1 - E.P.δ) * K') (hw' : w' ≤ om * (Ls E * Y'))
    (hY' : Y' ≤ phi E τb 0 * (1 - dc) * Y) (hR0 : 0 ≤ R')
    (hδ : 0 ≤ 1 - E.P.δ) (hag : 0 < E.P.α + E.P.γ) (hL : 0 ≤ Ls E)
    (hc : R * x + l * w - a ≤ g0 * (R' * a + l * w')) : t * K ≤ K' := by
  by_contra hlt
  push Not at hlt
  have hg := W.g0_pos
  set q := g0 * (phi E τb 0 * (1 - dc)) with hq
  -- work alone never makes up the difference
  have h1 : g0 * w' ≤ w := by
    have h2 := mul_le_mul_of_nonneg_left hw' hg.le
    have h3 := mul_le_mul_of_nonneg_left hY' (mul_nonneg hg.le (mul_nonneg hom hL))
    have h4 := mul_le_mul_of_nonneg_left W.work (mul_nonneg hom hY.le)
    rw [← hq] at h4
    have e : g0 * (om * Ls E) * (phi E τb 0 * (1 - dc) * Y) = om * Y * (q * Ls E) := by
      rw [hq]; ring
    nlinarith
  have h5 : R * x ≤ a * (1 + g0 * R') := by
    have := mul_le_mul_of_nonneg_left h1 hl
    nlinarith
  -- so claims alone would have to
  have h6 : R * K * x ≤ x * (K' + g0 * (R' * K')) := by
    have h7 : 0 ≤ 1 + g0 * R' := by positivity
    have := mul_le_mul_of_nonneg_right hax h7
    nlinarith [mul_le_mul_of_nonneg_right h5 hK.le]
  have h8 : R * K ≤ K' + g0 * (R' * K') := by
    rw [mul_comm (R * K) x] at h6
    exact le_of_mul_le_mul_left h6 hx
  have h9 := mul_le_mul_of_nonneg_left hR' hg.le
  have h10 := mul_le_mul_of_nonneg_left hY' (mul_nonneg hg.le hag.le)
  have h11 := mul_le_mul_of_nonneg_right W.claims hY.le
  rw [← hq] at h11
  have e : g0 * (E.P.α + E.P.γ) * (phi E τb 0 * (1 - dc) * Y) = q * (E.P.α + E.P.γ) * Y := by
    rw [hq]; ring
  have hd : 0 < 1 + g0 * (1 - E.P.δ) := by positivity
  have h13 := mul_lt_mul_of_pos_right hlt hd
  have h14 := mul_le_mul_of_nonneg_right W.capital hK.le
  nlinarith

end CompleteLoopHoursLasts

#print axioms CompleteLoopHoursLasts.gap_pos
#print axioms CompleteLoopHoursLasts.shrink_reg
#print axioms CompleteLoopHoursLasts.low_reg
#print axioms CompleteLoopHoursLasts.low_top
#print axioms CompleteLoopHoursLasts.G0_shrink
#print axioms CompleteLoopHoursLasts.low_D
#print axioms CompleteLoopHoursLasts.phi_facts
#print axioms CompleteLoopHoursLasts.phi_cont
#print axioms CompleteLoopHoursLasts.YM_low
#print axioms CompleteLoopHoursLasts.rentM_low
#print axioms CompleteLoopHoursLasts.low_scale
#print axioms CompleteLoopHoursLasts.claims_hold
