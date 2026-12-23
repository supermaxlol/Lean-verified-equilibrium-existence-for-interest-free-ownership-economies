/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteHours

/-!
# The levy split when labour's part is collected on wages

**Status: PARTIAL.** This file proves the one-node market and resource
response needed when labour's part of the levy is collected on wages, so
chosen hours and output move with the voted split. It does not prove the
general path or tree vote equilibrium. That remains **OPEN**: the existing
tree economy has a fixed production input `VData.prod` and fixed work cost
`VData.work`, while here both depend on the split at the node.

- `split_market_moves` (**PROVED**): moving the split toward capital income
  raises labour, output and every worker's hours, and never lowers rent.
- `nodeRes_eq` and `nodeRes_sub` (**PROVED**): a household's node resources
  in closed form, and their exact finite difference between two splits. The
  difference separates the old fixed-output slope term from the output and
  rent corrections created by chosen hours.
- `continuousOn_out`, `continuousOn_rent` and `continuousOn_nodeRes`
  (**PROVED**): output, rent and node resources are continuous in the split
  on any ballot interval that leaves positive net wages.
- `split_witness` (**PROVED**): the existing two-worker economy, with output
  doubling when the split moves from `1/16` to `1/2` at levy `1/4`.
- `no_levy_NEGATIVE` (**PROVED**): dropping the positive levy removes the
  strict output response.
-/

namespace CompleteLoopVoteLevyHours

open Set
open CompleteLoopHours CompleteLoopHoursMarket

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The wage levy rate when the total levy is `lam` and share `s` of it is
charged to capital income. -/
noncomputable def tau (lam s : ℝ) : ℝ := (1 - s) * lam

/-- Output at a node when labour's part of the levy is collected on wages. -/
noncomputable def out (G : HEcon I κ J) (K C lam s : ℝ) : ℝ :=
  YM G K C (tau lam s)

/-- Labour at a node under the same collection rule. -/
noncomputable def labour (G : HEcon I κ J) (K C lam s : ℝ) : ℝ :=
  NM G K C (tau lam s)

/-- Compute rent at a node under the same collection rule. -/
noncomputable def rentAt (G : HEcon I κ J) (K C lam s : ℝ) : ℝ :=
  rentM G K C (tau lam s)

/-- Household `j`'s chosen hours at a node under the same collection rule. -/
noncomputable def hoursAt (G : HEcon I κ J) (K C lam s : ℝ) (j : I) : ℝ :=
  hM G K C (tau lam s) j

/-- **Moving the split toward capital income moves the whole node market
(PROVED).** At fixed capital, capacity and total levy, a higher capital
share lowers the wage levy rate. Labour, output and every worker's hours
rise strictly, and rent does not fall. -/
theorem split_market_moves [DecidableEq J] {G : HEcon I κ J} (H : HReg G)
    {K C lam s s' : ℝ} (hK : 0 < K) (hC : 0 < C) (hlam : 0 < lam)
    (hs : s < s') (hs' : s' ≤ 1)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ) :
    labour G K C lam s < labour G K C lam s' ∧
      out G K C lam s < out G K C lam s' ∧
      (∀ j, 0 < G.e j → hoursAt G K C lam s j < hoursAt G K C lam s' j) ∧
      rentAt G K C lam s ≤ rentAt G K C lam s' := by
  have htau' : 0 ≤ tau lam s' := mul_nonneg (by linarith) hlam.le
  have htau : tau lam s' < tau lam s := by
    unfold tau
    exact mul_lt_mul_of_pos_right (by linarith) hlam
  obtain ⟨hN, hY, hh, hr⟩ := levy_moves_hours H hK hC htau' htau hroom
  exact ⟨hN, hY, hh, hr⟩

/-- A household's resources at one node, before saving: its claim share `x`
of capital income, rent paid out, undepreciated capital and investment,
plus its labour share `ell` of net pay less the cost of work. -/
noncomputable def nodeRes (G : HEcon I κ J) (K C lam s x ell invest : ℝ) : ℝ :=
  x * ((G.P.α - s * lam) * out G K C lam s + rentAt G K C lam s - invest
      + (1 - G.P.δ) * K)
    + ell * (netPay G K C (tau lam s) - workCost G K C (tau lam s))

/-- **Node resources in closed form (PROVED).** Labour's net resources are
the share `(1 - α - γ - (1 - s) * lam) / (1 + ψ)` of the output that the
split itself induces. -/
theorem nodeRes_eq {G : HEcon I κ J} (H : HReg G) {K C lam s x ell invest : ℝ}
    (hK : 0 < K) (hC : 0 < C) (h0 : 0 ≤ tau lam s)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ) :
    nodeRes G K C lam s x ell invest
      = x * ((G.P.α - s * lam) * out G K C lam s + rentAt G K C lam s - invest
          + (1 - G.P.δ) * K)
        + ell * ((1 - G.P.α - G.P.γ - tau lam s) * out G K C lam s
          / (1 + G.ψ)) := by
  unfold nodeRes out
  rw [netX_eq H hK hC h0 hroom]

/-- **The exact split slope correction (PROVED).** Between two splits, the
change in node resources is the old fixed-output term
`(s' - s) * lam * (ell / (1 + ψ) - x) * out s'`, plus the change in output
at the resource coefficient of the first split, plus the claim share of the
change in rent. The last two terms are absent when labour's levy part is a
head charge and output does not move with the split. -/
theorem nodeRes_sub {G : HEcon I κ J} (H : HReg G)
    {K C lam s s' x ell invest : ℝ} (hK : 0 < K) (hC : 0 < C)
    (h0 : 0 ≤ tau lam s) (hroom : tau lam s < 1 - G.P.α - G.P.γ)
    (h0' : 0 ≤ tau lam s') (hroom' : tau lam s' < 1 - G.P.α - G.P.γ) :
    nodeRes G K C lam s' x ell invest - nodeRes G K C lam s x ell invest
      = (s' - s) * lam * (ell / (1 + G.ψ) - x) * out G K C lam s'
        + (x * G.P.α + ell * (1 - G.P.α - G.P.γ) / (1 + G.ψ)
            - lam * (x * s + ell * (1 - s) / (1 + G.ψ)))
          * (out G K C lam s' - out G K C lam s)
        + x * (rentAt G K C lam s' - rentAt G K C lam s) := by
  rw [nodeRes_eq H hK hC h0' hroom', nodeRes_eq H hK hC h0 hroom]
  have hψ : (1 + G.ψ) ≠ 0 := (one_add_psi H).ne'
  unfold tau
  field_simp
  ring

section Continuity

variable {G : HEcon I κ J} (H : HReg G) {K C lam lo hi : ℝ}

private theorem mapsTo_dom (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    MapsTo (fun s => ((K, C, tau lam s) : ℝ × ℝ × ℝ)) (Icc lo hi) (Dom G) := by
  intro s hs
  refine ⟨hK, hC, mul_nonneg (by linarith [hs.2]) hlam, ?_⟩
  have hle : tau lam s ≤ tau lam lo := by
    unfold tau
    exact mul_le_mul_of_nonneg_right (by linarith [hs.1]) hlam
  exact lt_of_le_of_lt hle hroom

include H

/-- **Output is continuous in the split (PROVED)** on a ballot interval
that leaves positive net wages. -/
theorem continuousOn_out (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s => out G K C lam s) (Icc lo hi) := by
  have hg : Continuous fun s : ℝ => ((K, C, tau lam s) : ℝ × ℝ × ℝ) := by
    unfold tau
    fun_prop
  have hc := (YM_contOn H).comp hg.continuousOn (mapsTo_dom hK hC hlam hhi hroom)
  refine hc.congr (fun s _ => ?_)
  rfl

/-- **Rent is continuous in the split (PROVED)** on the same interval. -/
theorem continuousOn_rent (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s => rentAt G K C lam s) (Icc lo hi) := by
  have hg : Continuous fun s : ℝ => ((K, C, tau lam s) : ℝ × ℝ × ℝ) := by
    unfold tau
    fun_prop
  have hc := (rentM_contOn H).comp hg.continuousOn (mapsTo_dom hK hC hlam hhi hroom)
  refine hc.congr (fun s _ => ?_)
  rfl

/-- **Node resources are continuous in the split (PROVED)** on the same
interval, for fixed claim share, labour share and investment. -/
theorem continuousOn_nodeRes (hK : 0 < K) (hC : 0 < C) (hlam : 0 ≤ lam)
    (hhi : hi ≤ 1) (hroom : tau lam lo < 1 - G.P.α - G.P.γ)
    (x ell invest : ℝ) :
    ContinuousOn (fun s => nodeRes G K C lam s x ell invest) (Icc lo hi) := by
  have hY := continuousOn_out H hK hC hlam hhi hroom
  have hr := continuousOn_rent H hK hC hlam hhi hroom
  have hcont : ContinuousOn (fun s => x * ((G.P.α - s * lam) * out G K C lam s
        + rentAt G K C lam s - invest + (1 - G.P.δ) * K)
      + ell * ((1 - G.P.α - G.P.γ - tau lam s) * out G K C lam s
        / (1 + G.ψ))) (Icc lo hi) := by
    apply ContinuousOn.add
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.add
      · apply ContinuousOn.sub
        · apply ContinuousOn.add
          · exact (continuousOn_const.sub
              (continuousOn_id.mul continuousOn_const)).mul hY
          · exact hr
        · exact continuousOn_const
      · exact continuousOn_const
    · apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.div_const
      apply ContinuousOn.mul _ hY
      exact continuousOn_const.sub
        ((continuousOn_const.sub continuousOn_id).mul continuousOn_const)
  exact hcont.congr fun s hs => (nodeRes_eq (G := G) (K := K) (C := C)
      (lam := lam) (s := s) (x := x) (ell := ell) (invest := invest) H hK hC
      (mul_nonneg (by linarith [hs.2, hhi]) hlam)
      (lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (by linarith [hs.1]) hlam) hroom)).symm

end Continuity

/-- **Witness (PROVED).** In the existing two-worker economy at capital one,
capacity sixteen and total levy one quarter, moving the capital share of
the levy from `1/16` to `1/2` raises output from `6` to `12`, labour from
`1/4` to `1`, and both workers' hours. -/
theorem split_witness :
    out witM 1 16 (1 / 4) (1 / 16) = 6 ∧
      out witM 1 16 (1 / 4) (1 / 2) = 12 ∧
      labour witM 1 16 (1 / 4) (1 / 16) = 1 / 4 ∧
      labour witM 1 16 (1 / 4) (1 / 2) = 1 ∧
      hoursAt witM 1 16 (1 / 4) (1 / 16) 1 = 1 / 20 ∧
      hoursAt witM 1 16 (1 / 4) (1 / 2) 1 = 1 / 5 ∧
      hoursAt witM 1 16 (1 / 4) (1 / 16) 2 = 1 / 10 ∧
      hoursAt witM 1 16 (1 / 4) (1 / 2) 2 = 2 / 5 := by
  obtain ⟨⟨-, hn1, hy1, -⟩, ⟨-, -, -, -⟩, ⟨-, hn3, hy3⟩, hh1, hh2, hh3, hh4⟩ :=
    market_witness
  have e1 : tau (1 / 4 : ℝ) (1 / 16) = 15 / 64 := by unfold tau; norm_num
  have e2 : tau (1 / 4 : ℝ) (1 / 2) = 1 / 8 := by unfold tau; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show YM witM 1 16 (tau (1 / 4) (1 / 16)) = 6
    rw [e1]; exact hy3
  · show YM witM 1 16 (tau (1 / 4) (1 / 2)) = 12
    rw [e2]; exact hy1
  · show NM witM 1 16 (tau (1 / 4) (1 / 16)) = 1 / 4
    rw [e1]; exact hn3
  · show NM witM 1 16 (tau (1 / 4) (1 / 2)) = 1
    rw [e2]; exact hn1
  · show hM witM 1 16 (tau (1 / 4) (1 / 16)) 1 = 1 / 20
    rw [e1]; exact hh3
  · show hM witM 1 16 (tau (1 / 4) (1 / 2)) 1 = 1 / 5
    rw [e2]; exact hh1
  · show hM witM 1 16 (tau (1 / 4) (1 / 16)) 2 = 1 / 10
    rw [e1]; exact hh4
  · show hM witM 1 16 (tau (1 / 4) (1 / 2)) 2 = 2 / 5
    rw [e2]; exact hh2

/-- **NEGATIVE: drop the positive levy.** With no levy, changing the split
does not change output, so the strict response in `split_market_moves`
fails. -/
theorem no_levy_NEGATIVE {G : HEcon I κ J} {K C s s' : ℝ} :
    ¬ out G K C 0 s < out G K C 0 s' := by
  simp [out, tau]

end CompleteLoopVoteLevyHours

#print axioms CompleteLoopVoteLevyHours.split_market_moves
#print axioms CompleteLoopVoteLevyHours.nodeRes_eq
#print axioms CompleteLoopVoteLevyHours.nodeRes_sub
#print axioms CompleteLoopVoteLevyHours.continuousOn_out
#print axioms CompleteLoopVoteLevyHours.continuousOn_rent
#print axioms CompleteLoopVoteLevyHours.continuousOn_nodeRes
#print axioms CompleteLoopVoteLevyHours.split_witness
#print axioms CompleteLoopVoteLevyHours.no_levy_NEGATIVE
