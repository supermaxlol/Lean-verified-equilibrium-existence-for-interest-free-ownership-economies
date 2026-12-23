/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyHours

/-!
# Ballot slope and household optimality when the levy moves hours

**Status: PARTIAL.** This file is the ballot-slope layer for the levy split
when labour's part of the levy is collected on wages. It builds on
`CompleteLoopVoteLevyHours.nodeRes_sub` and
`CompleteLoopVoteLevyHours.continuousOn_nodeRes`, and on
`CompleteLoopHoursMarket.market_clears` for household optimality. It does
not prove finite-tree or infinite-horizon vote existence. That remains
**OPEN**: the corrected slope below is a finite difference between two
splits, continuous away from the diagonal, and no derivative at the
diagonal, capital or capacity floor uniform in the split, investment
ballot, or infinite-horizon limit is claimed here.

- `gain_eq` (**PROVED**): the gain from moving the split is exactly the
  old fixed-output term plus the output correction plus the rent
  correction. Neither correction is dropped or signed away.
- `coeff_eq` (**PROVED**): the output-correction coefficient is the claim
  share times capital's net share plus the labour share times labour's
  net share after the wage levy and the cost of work.
- `gain_pos_pure_worker` and `gain_neg_pure_owner` (**PROVED**): a pure
  worker gains strictly from moving the split toward capital income,
  because the fixed-output term and the output correction are both
  positive and there is no rent correction. A pure owner loses strictly
  when capital's share does not exceed the levy charged to it at the
  first split and the rent correction is non-positive (a named
  hypothesis, since rent does not fall), because the fixed-output and
  output terms are then non-positive and the fixed-output term is
  negative.
- `continuousOn_gain`, `continuousOn_fixedTerm`, `continuousOn_outCorr`,
  `continuousOn_rentCorr` and `continuousOn_slope_off_diagonal`
  (**PROVED**): the gain and each correction are continuous in the
  proposed split on a ballot interval leaving positive net wages, and
  the finite-difference slope is continuous away from the diagonal.
- `hours_best_at_split` (**PROVED**): at the split-dependent net wage,
  with no head charge, each household's chosen hours are its unique best
  hours.
- `slope_witness` (**PROVED**): the two-worker witness economy, where a
  pure worker gains from the split move that doubles output, and chosen
  hours at the new split are uniquely best.
- `no_levy_gain_NEGATIVE` (**PROVED**): dropping the positive levy makes
  the gain exactly zero, so the strict worker gain fails.
-/

namespace CompleteLoopVoteLevySlope

open Set
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteLevyHours

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The coefficient of the output correction in `nodeRes_sub`. -/
noncomputable def coeff (G : HEcon I κ J) (lam s x ell : ℝ) : ℝ :=
  x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
    - lam * (x * s + ell * (1 - s) / (1 + G.ψ))

/-- The old fixed-output ballot term: what the gain would be if output
and rent did not move with the split. -/
noncomputable def fixedTerm (G : HEcon I κ J) (K C lam s s' x ell : ℝ) : ℝ :=
  (s' - s) * lam * (ell / (1 + G.ψ) - x) * out G K C lam s'

/-- The output correction: output itself rises when the split moves
toward capital income, and this term prices that rise. -/
noncomputable def outCorr (G : HEcon I κ J) (K C lam s s' x ell : ℝ) : ℝ :=
  coeff G lam s x ell * (out G K C lam s' - out G K C lam s)

/-- The rent correction: rent does not fall when the split moves toward
capital income, and the claim share receives that change. -/
noncomputable def rentCorr (G : HEcon I κ J) (K C lam s s' x : ℝ) : ℝ :=
  x * (rentAt G K C lam s' - rentAt G K C lam s)

/-- A household's gain in node resources from moving the split from `s`
to `s'`, at fixed claim share, labour share and investment. -/
noncomputable def gain (G : HEcon I κ J) (K C lam s s' x ell invest : ℝ) : ℝ :=
  nodeRes G K C lam s' x ell invest - nodeRes G K C lam s x ell invest

/-- The finite-difference ballot slope between two distinct splits. -/
noncomputable def slope (G : HEcon I κ J) (K C lam s s' x ell invest : ℝ) : ℝ :=
  gain G K C lam s s' x ell invest / (s' - s)

/-- The net wage per efficiency hour at a node with total levy `lam` and
capital share `s` of the levy. There is no head charge. -/
noncomputable def wageAt (G : HEcon I κ J) (K C lam s : ℝ) : ℝ :=
  wM G K C (tau lam s)

/-- **The corrected gain decomposition (PROVED).** The gain is the
fixed-output term plus the output correction plus the rent correction,
exactly as in `nodeRes_sub`. -/
theorem gain_eq {G : HEcon I κ J} (H : HReg G)
    {K C lam s s' x ell invest : ℝ} (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (h0' : 0 ≤ tau lam s') (hroom' : tau lam s' < 1 - G.P.α - G.P.γ) :
    gain G K C lam s s' x ell invest
      = fixedTerm G K C lam s s' x ell + outCorr G K C lam s s' x ell
        + rentCorr G K C lam s s' x := by
  unfold gain fixedTerm outCorr rentCorr coeff
  exact nodeRes_sub H hK hC h0 hroom h0' hroom'

/-- **The output-correction coefficient in shares (PROVED).** It is the
claim share times capital's share net of its levy charge, plus the
labour share times labour's share net of the wage levy and the cost of
work. -/
theorem coeff_eq {G : HEcon I κ J} (H : HReg G) {lam s x ell : ℝ} :
    coeff G lam s x ell
      = x * (G.P.α - lam * s)
        + ell * ((1 - G.P.α - G.P.γ - tau lam s) / (1 + G.ψ)) := by
  have hψ : (1 + G.ψ) ≠ 0 := (one_add_psi H).ne'
  unfold coeff tau
  field_simp
  ring

/-- **Sign from the three terms (PROVED).** If the fixed-output term is
positive and neither correction is negative, the gain is positive. -/
theorem gain_pos_of_terms {G : HEcon I κ J} (H : HReg G)
    {K C lam s s' x ell invest : ℝ} (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (h0' : 0 ≤ tau lam s') (hroom' : tau lam s' < 1 - G.P.α - G.P.γ)
    (hfixed : 0 < fixedTerm G K C lam s s' x ell)
    (hout : 0 ≤ outCorr G K C lam s s' x ell)
    (hrent : 0 ≤ rentCorr G K C lam s s' x) :
    0 < gain G K C lam s s' x ell invest := by
  rw [gain_eq H hK hC h0 hroom h0' hroom']
  linarith

/-- **Sign from the three terms, downward (PROVED).** If the
fixed-output term is negative and neither correction is positive, the
gain is negative. -/
theorem gain_neg_of_terms {G : HEcon I κ J} (H : HReg G)
    {K C lam s s' x ell invest : ℝ} (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (h0' : 0 ≤ tau lam s') (hroom' : tau lam s' < 1 - G.P.α - G.P.γ)
    (hfixed : fixedTerm G K C lam s s' x ell < 0)
    (hout : outCorr G K C lam s s' x ell ≤ 0)
    (hrent : rentCorr G K C lam s s' x ≤ 0) :
    gain G K C lam s s' x ell invest < 0 := by
  rw [gain_eq H hK hC h0 hroom h0' hroom']
  linarith

section Signs

variable [DecidableEq J] {G : HEcon I κ J} (H : HReg G)
  {K C lam s s' invest : ℝ}
include H

/-- **A pure worker gains from moving the split toward capital income
(PROVED).** With no claim share, the fixed-output term is positive, the
output correction is positive because output rises and labour's net
share is positive, and there is no rent correction. -/
theorem gain_pos_pure_worker (hK : 0 < K) (hC : 0 < C) (hlam : 0 < lam)
    (hs : s < s') (hs' : s' ≤ 1)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ) {ell : ℝ} (hell : 0 < ell) :
    0 < gain G K C lam s s' 0 ell invest := by
  have h0 : 0 ≤ tau lam s := by
    have hs0 : s ≤ 1 := le_of_lt (lt_of_lt_of_le hs hs')
    unfold tau
    exact mul_nonneg (by linarith) hlam.le
  have h0' : 0 ≤ tau lam s' := by
    unfold tau
    exact mul_nonneg (by linarith) hlam.le
  have htau : tau lam s' < tau lam s := by
    unfold tau
    exact mul_lt_mul_of_pos_right (by linarith) hlam
  have hroom' : tau lam s' < 1 - G.P.α - G.P.γ := lt_trans htau hroom
  obtain ⟨-, hY, -, -⟩ := split_market_moves H hK hC hlam hs hs' hroom
  have hY' : 0 < out G K C lam s' := YM_pos H hK hC h0' hroom'
  have hψ : 0 < 1 + G.ψ := one_add_psi H
  refine gain_pos_of_terms H hK hC h0 hroom h0' hroom' ?_ ?_ ?_
  · unfold fixedTerm
    have h1 : 0 < ell / (1 + G.ψ) - 0 := by
      rw [sub_zero]
      exact div_pos hell hψ
    exact mul_pos (mul_pos (mul_pos (sub_pos.mpr hs) hlam) h1) hY'
  · unfold outCorr
    have hcoeff : 0 < coeff G lam s 0 ell := by
      rw [coeff_eq H]
      simp only [zero_mul, zero_add]
      exact mul_pos hell (div_pos (sub_pos.mpr hroom) hψ)
    exact (mul_pos hcoeff (sub_pos.mpr hY)).le
  · unfold rentCorr
    simp

/-- **A pure owner loses from moving the split toward capital income
when capital's share does not exceed its levy charge (PROVED).** With
no labour share, the fixed-output term is negative, the output
correction is non-positive. The rent correction is assumed
non-positive as a named hypothesis: rent itself does not fall when the
split moves toward capital, so this does not follow from the market
response alone and is not claimed to. -/
theorem gain_neg_pure_owner (hK : 0 < K) (hC : 0 < C) (hlam : 0 < lam)
    (hs : s < s') (hs' : s' ≤ 1)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ) {x : ℝ} (hx : 0 < x)
    (hα : G.P.α ≤ lam * s) (hrent : rentCorr G K C lam s s' x ≤ 0) :
    gain G K C lam s s' x 0 invest < 0 := by
  have h0 : 0 ≤ tau lam s := by
    have hs0 : s ≤ 1 := le_of_lt (lt_of_lt_of_le hs hs')
    unfold tau
    exact mul_nonneg (by linarith) hlam.le
  have h0' : 0 ≤ tau lam s' := by
    unfold tau
    exact mul_nonneg (by linarith) hlam.le
  have htau : tau lam s' < tau lam s := by
    unfold tau
    exact mul_lt_mul_of_pos_right (by linarith) hlam
  have hroom' : tau lam s' < 1 - G.P.α - G.P.γ := lt_trans htau hroom
  obtain ⟨-, hY, -, hr⟩ := split_market_moves H hK hC hlam hs hs' hroom
  have hY' : 0 < out G K C lam s' := YM_pos H hK hC h0' hroom'
  refine gain_neg_of_terms H hK hC h0 hroom h0' hroom' ?_ ?_ ?_
  · unfold fixedTerm
    have h1 : (0 : ℝ) / (1 + G.ψ) - x < 0 := by simp [hx]
    have h2 : 0 < (s' - s) * lam := mul_pos (sub_pos.mpr hs) hlam
    have h3 : (s' - s) * lam * ((0 : ℝ) / (1 + G.ψ) - x) < 0 :=
      mul_neg_of_pos_of_neg h2 h1
    exact mul_neg_of_neg_of_pos h3 hY'
  · unfold outCorr
    have hcoeff : coeff G lam s x 0 ≤ 0 := by
      rw [coeff_eq H]
      simp only [zero_mul, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hx.le (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sub_pos.mpr hY).le
  · exact hrent

end Signs

section Continuity

variable {G : HEcon I κ J} (H : HReg G) {K C lam lo hi s x ell invest : ℝ}
include H

/-- **The gain is continuous in the proposed split (PROVED)** on a
ballot interval leaving positive net wages. -/
theorem continuousOn_gain (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s' => gain G K C lam s s' x ell invest) (Icc lo hi) := by
  unfold gain
  exact (continuousOn_nodeRes H hK hC hlam hhi hroom x ell invest).sub
    continuousOn_const

/-- **The fixed-output term is continuous in the proposed split
(PROVED)** on the same interval. -/
theorem continuousOn_fixedTerm (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s' => fixedTerm G K C lam s s' x ell) (Icc lo hi) := by
  unfold fixedTerm
  exact (((continuousOn_id.sub continuousOn_const).mul continuousOn_const).mul
    continuousOn_const).mul (continuousOn_out H hK hC hlam hhi hroom)

/-- **The output correction is continuous in the proposed split
(PROVED)** on the same interval. The coefficient is read at the first
split, as in `nodeRes_sub`. -/
theorem continuousOn_outCorr (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s' => outCorr G K C lam s s' x ell) (Icc lo hi) := by
  unfold outCorr
  exact continuousOn_const.mul
    ((continuousOn_out H hK hC hlam hhi hroom).sub continuousOn_const)

/-- **The rent correction is continuous in the proposed split
(PROVED)** on the same interval. -/
theorem continuousOn_rentCorr (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s' => rentCorr G K C lam s s' x) (Icc lo hi) := by
  unfold rentCorr
  exact continuousOn_const.mul
    ((continuousOn_rent H hK hC hlam hhi hroom).sub continuousOn_const)

/-- **The finite-difference slope is continuous away from the diagonal
(PROVED).** No continuity at the diagonal is claimed: that would need a
derivative of node resources in the split, which is not proved here. -/
theorem continuousOn_slope_off_diagonal (hK : 0 < K) (hC : 0 < C)
    (hlam : 0 ≤ lam) (hhi : hi ≤ 1)
    (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s' => slope G K C lam s s' x ell invest)
      (Icc lo hi \ {s}) := by
  unfold slope
  refine ContinuousOn.div
    ((continuousOn_gain H hK hC hlam hhi hroom).mono diff_subset)
    ((continuousOn_id.sub continuousOn_const).mono diff_subset) ?_
  intro s' hs'
  exact sub_ne_zero.mpr (by simpa using hs'.2)

end Continuity

/-- **The gain is the split move times the slope (PROVED)** between
distinct splits. -/
theorem gain_eq_mul_slope {G : HEcon I κ J} {K C lam s s' x ell invest : ℝ}
    (hs : s' ≠ s) :
    gain G K C lam s s' x ell invest
      = (s' - s) * slope G K C lam s s' x ell invest := by
  unfold slope
  field_simp [sub_ne_zero.mpr hs]

/-- **Slope sign is gain sign for an upward split move (PROVED).** -/
theorem slope_pos_iff_gain_pos {G : HEcon I κ J}
    {K C lam s s' x ell invest : ℝ} (hs : s < s') :
    0 < slope G K C lam s s' x ell invest
      ↔ 0 < gain G K C lam s s' x ell invest := by
  rw [gain_eq_mul_slope (ne_of_gt hs)]
  constructor
  · intro h
    exact mul_pos (sub_pos.mpr hs) h
  · intro h
    exact pos_of_mul_pos_right h (sub_pos.mpr hs).le

section Optimality

variable [DecidableEq J] {G : HEcon I κ J} (H : HReg G)
  {K C lam s : ℝ}
include H

/-- **Household optimality at split-dependent wages (PROVED).** At the
net wage induced by the node's levy and split, with no head charge,
each household's chosen hours are its unique best hours. This is the
first component of `market_clears` read at `tau lam s`. -/
theorem hours_best_at_split (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (j : I) {n : ℝ} (hn : 0 ≤ n) :
    wageAt G K C lam s * G.e j * n - cost G.ψ (G.χ j) n
        ≤ wageAt G K C lam s * G.e j * hoursAt G K C lam s j
          - cost G.ψ (G.χ j) (hoursAt G K C lam s j) ∧
      (wageAt G K C lam s * G.e j * n - cost G.ψ (G.χ j) n
        = wageAt G K C lam s * G.e j * hoursAt G K C lam s j
          - cost G.ψ (G.χ j) (hoursAt G K C lam s j)
        → n = hoursAt G K C lam s j) := by
  unfold wageAt CompleteLoopVoteLevyHours.hoursAt
  exact (market_clears H hK hC h0 hroom).1 j n hn

/-- **Any other hours are strictly worse at the split wage (PROVED).** -/
theorem hours_strict_at_split (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (j : I) {n : ℝ} (hn : 0 ≤ n) (hne : n ≠ hoursAt G K C lam s j) :
    wageAt G K C lam s * G.e j * n - cost G.ψ (G.χ j) n
      < wageAt G K C lam s * G.e j * hoursAt G K C lam s j
        - cost G.ψ (G.χ j) (hoursAt G K C lam s j) := by
  obtain ⟨hle, huniq⟩ := hours_best_at_split H hK hC h0 hroom j hn
  exact lt_of_le_of_ne hle (fun he => hne (huniq he))

end Optimality

/-- **Witness (PROVED).** In the two-worker economy at capital one,
capacity sixteen and total levy one quarter, a pure worker with labour
share one fifth gains strictly when the split moves from `1/16` to
`1/2`, the move that doubles output from `6` to `12`. At the new split,
worker one's chosen hours `1/5` are uniquely best at the split wage. -/
theorem slope_witness :
    0 < gain witM 1 16 (1 / 4) (1 / 16) (1 / 2) 0 (1 / 5) 0 ∧
      out witM 1 16 (1 / 4) (1 / 16) = 6 ∧
      out witM 1 16 (1 / 4) (1 / 2) = 12 ∧
      CompleteLoopVoteLevyHours.hoursAt witM 1 16 (1 / 4) (1 / 2) 1 = 1 / 5 ∧
      ∀ n : ℝ, 0 ≤ n →
        wageAt witM 1 16 (1 / 4) (1 / 2) * witM.e 1 * n
            - cost witM.ψ (witM.χ 1) n
          ≤ wageAt witM 1 16 (1 / 4) (1 / 2) * witM.e 1 * (1 / 5)
            - cost witM.ψ (witM.χ 1) (1 / 5) ∧
        (wageAt witM 1 16 (1 / 4) (1 / 2) * witM.e 1 * n
            - cost witM.ψ (witM.χ 1) n
          = wageAt witM 1 16 (1 / 4) (1 / 2) * witM.e 1 * (1 / 5)
            - cost witM.ψ (witM.χ 1) (1 / 5) → n = 1 / 5) := by
  have hroom : tau (1 / 4 : ℝ) (1 / 16) < 1 - witM.P.α - witM.P.γ := by
    have hshare : (1 : ℝ) - witM.P.α - witM.P.γ = 1 / 4 := by
      show 1 - witP.α - witP.γ = 1 / 4
      norm_num [witP]
    rw [hshare]
    norm_num [tau]
  obtain ⟨hy1, hy2, -, -, -, hh1, -, -⟩ := split_witness
  refine ⟨gain_pos_pure_worker witM_reg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hroom (by norm_num),
    hy1, hy2, hh1, fun n hn => ?_⟩
  have h0 : 0 ≤ tau (1 / 4 : ℝ) (1 / 2) := by norm_num [tau]
  have hroom' : tau (1 / 4 : ℝ) (1 / 2) < 1 - witM.P.α - witM.P.γ := by
    have hshare : (1 : ℝ) - witM.P.α - witM.P.γ = 1 / 4 := by
      show 1 - witP.α - witP.γ = 1 / 4
      norm_num [witP]
    rw [hshare]
    norm_num [tau]
  have hbest := hours_best_at_split (K := 1) (C := 16) (lam := 1 / 4) (s := 1 / 2) witM_reg (by norm_num) (by norm_num)
    h0 hroom' 1 hn
  rwa [hh1] at hbest

/-- **NEGATIVE: drop the positive levy.** With no levy, moving the split
changes nothing, so the strict pure-worker gain fails. -/
theorem no_levy_gain_NEGATIVE {G : HEcon I κ J} {K C s s' x ell invest : ℝ} :
    gain G K C 0 s s' x ell invest = 0 ∧
      ¬ 0 < gain G K C 0 s s' x ell invest := by
  have h : gain G K C 0 s s' x ell invest = 0 := by
    simp [gain, nodeRes, tau, out, rentAt]
  exact ⟨h, by rw [h]; exact lt_irrefl 0⟩

end CompleteLoopVoteLevySlope

#print axioms CompleteLoopVoteLevySlope.gain_eq
#print axioms CompleteLoopVoteLevySlope.coeff_eq
#print axioms CompleteLoopVoteLevySlope.gain_pos_pure_worker
#print axioms CompleteLoopVoteLevySlope.gain_neg_pure_owner
#print axioms CompleteLoopVoteLevySlope.continuousOn_gain
#print axioms CompleteLoopVoteLevySlope.continuousOn_fixedTerm
#print axioms CompleteLoopVoteLevySlope.continuousOn_outCorr
#print axioms CompleteLoopVoteLevySlope.continuousOn_rentCorr
#print axioms CompleteLoopVoteLevySlope.continuousOn_slope_off_diagonal
#print axioms CompleteLoopVoteLevySlope.slope_pos_iff_gain_pos
#print axioms CompleteLoopVoteLevySlope.hours_best_at_split
#print axioms CompleteLoopVoteLevySlope.hours_strict_at_split
#print axioms CompleteLoopVoteLevySlope.slope_witness
#print axioms CompleteLoopVoteLevySlope.no_levy_gain_NEGATIVE
