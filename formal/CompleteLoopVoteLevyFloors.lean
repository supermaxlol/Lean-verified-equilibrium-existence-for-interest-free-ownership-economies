/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteHours

/-!
# Capital and capacity floors uniform in the levy split

**Status: PARTIAL / OPEN.** This file proves the one-node capital and
capacity floors needed when labour's part of the levy is collected on
wages. It does not prove finite-tree or infinite-horizon vote existence.

At total levy `lam` and capital share `s`, the wage levy rate is
`(1 - s) * lam`. Over a ballot interval `s ∈ [tlo, thi]` and levies
`lam ≤ lbar`, the worst wage rate is `(1 - tlo) * lbar`: it gives the
least output and the least rent. Capital's own levy share is worst at
the other end, `thi * lbar`. The floors below use both worst cases at
once, so one floor serves every split in the interval.

- `output_rent_uniform` (**PROVED**): output and rent at any split are
  at least their values at the worst wage rate, with output also
  bounded by the least capital, least capacity and worst rate corner.
- `capital_floor_le` (**PROVED**): capital income, after investment no
  larger than rent, is at least `capitalFloor`, uniformly in the split.
- `capacity_floor_le` (**PROVED**): investment at least the floor call
  carries capacity out at or above its floor.
- `floors_uniform_split` (**PROVED**): the three floors together, under
  the floor-rent condition read at the worst wage rate.
- `floors_witness` (**PROVED**): the existing two-worker economy.
- `thi_floor_NEGATIVE` (**PROVED**): reading the output floor at `thi`
  instead of the worst split `tlo` is false.
- `capacity_invest_NEGATIVE` (**PROVED**): dropping investment at least
  the floor call breaks the capacity floor.

Built on `CompleteLoopHoursMarket.YM_corners`,
`CompleteLoopHoursMarket.levy_moves_hours` and
`CompleteLoopHoursMarket.rentM_corners`. Existence, household optimality
on the tree, ballot slopes and the infinite-horizon limit remain OPEN.
-/

namespace CompleteLoopVoteLevyFloors

open Set
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteHours

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- The worst wage levy rate over the ballot interval: the smallest
capital share `tlo` at the largest total levy `lbar`. -/
noncomputable def worstTau (tlo lbar : ℝ) : ℝ := (1 - tlo) * lbar

/-- Capital income at a node when labour's levy part is collected on
wages: capital's share less its part of the levy, rent after
investment, and undepreciated capital. -/
noncomputable def capIncome (G : HEcon I κ J) (K C lam s invest : ℝ) : ℝ :=
  (G.P.α - s * lam) * YM G K C ((1 - s) * lam)
    + (rentM G K C ((1 - s) * lam) - invest) + (1 - G.P.δ) * K

/-- The capital floor uniform in the split: capital keeps
`α - thi * lbar` of output at the worst wage rate, least capital and
least capacity, plus undepreciated least capital. -/
noncomputable def capitalFloor (G : HEcon I κ J)
    (klo clo tlo thi lbar : ℝ) : ℝ :=
  (G.P.α - thi * lbar) * YM G klo clo (worstTau tlo lbar)
    + (1 - G.P.δ) * klo

/-- The first call on rent: what keeps capacity at its floor `cl`. -/
noncomputable def capacityBase (bc dc C cl : ℝ) : ℝ :=
  bc * max 0 (cl - (1 - dc) * C)

/-- Capacity carried out after investment. -/
noncomputable def capNext (dc bc C invest : ℝ) : ℝ :=
  (1 - dc) * C + invest / bc

section Uniform

variable {G : HEcon I κ J} (H : HReg G)
  {klo khi clo chi lam lbar s tlo thi K C invest : ℝ}
include H

/-- The wage rate at any split and levy in range lies between zero and
the worst rate. -/
omit H in
theorem tau_mem_worst (htlo0 : 0 ≤ tlo) (htlo : tlo ≤ thi) (hthi : thi ≤ 1)
    (hlam : lam ∈ Icc 0 lbar) (hs : s ∈ Icc tlo thi) :
    (1 - s) * lam ∈ Icc 0 (worstTau tlo lbar) := by
  refine ⟨mul_nonneg (by linarith [hs.2]) hlam.1, ?_⟩
  unfold worstTau
  exact mul_le_mul (by linarith [hs.1]) hlam.2 hlam.1 (by linarith)

/-- **Output and rent floors uniform in the split (PROVED).** Output is
at least output at least capital, least capacity and the worst wage
rate. Rent is at least rent at the same capital and capacity but the
worst wage rate, so a floor-rent condition checked at the worst rate
covers every split. -/
theorem output_rent_uniform [DecidableEq J] (hklo : 0 < klo) (hclo : 0 < clo)
    (htlo0 : 0 ≤ tlo) (htlo : tlo ≤ thi) (hthi : thi ≤ 1)
    (hwage : worstTau tlo lbar < 1 - G.P.α - G.P.γ)
    (hK : K ∈ Icc klo khi) (hC : C ∈ Icc clo chi)
    (hlam : lam ∈ Icc 0 lbar) (hs : s ∈ Icc tlo thi) :
    0 < YM G klo clo (worstTau tlo lbar) ∧
      YM G klo clo (worstTau tlo lbar) ≤ YM G K C ((1 - s) * lam) ∧
      YM G K C ((1 - s) * lam) ≤ YM G khi chi 0 ∧
      rentM G K C (worstTau tlo lbar) ≤ rentM G K C ((1 - s) * lam) ∧
      0 ≤ rentM G K C ((1 - s) * lam) := by
  have htau := tau_mem_worst htlo0 htlo hthi hlam hs
  have hK0 : 0 < K := hklo.trans_le hK.1
  have hC0 : 0 < C := hclo.trans_le hC.1
  obtain ⟨hy0, hylo, hyhi⟩ :=
    YM_corners H hklo hclo le_rfl hwage hK hC htau
  have hrent : rentM G K C (worstTau tlo lbar)
      ≤ rentM G K C ((1 - s) * lam) := by
    rcases htau.2.eq_or_lt with he | hlt
    · rw [← he]
    · exact (levy_moves_hours H hK0 hC0 htau.1 hlt hwage).2.2.2
  have hrent0 : 0 ≤ rentM G K C ((1 - s) * lam) :=
    (rentM_corners H hklo hclo le_rfl hwage hK hC htau).1
  exact ⟨hy0, hylo, hyhi, hrent, hrent0⟩

/-- **The capital floor uniform in the split (PROVED).** If capital
keeps a positive share at the largest levy and the split worst for it,
`thi * lbar < α`, and investment is no larger than rent, then capital
income at every split is at least `capitalFloor`. -/
theorem capital_floor_le [DecidableEq J] (hklo : 0 < klo) (hclo : 0 < clo)
    (htlo0 : 0 ≤ tlo) (htlo : tlo ≤ thi) (hthi : thi ≤ 1)
    (hwage : worstTau tlo lbar < 1 - G.P.α - G.P.γ)
    (hcap : thi * lbar < G.P.α)
    (hK : K ∈ Icc klo khi) (hC : C ∈ Icc clo chi)
    (hlam : lam ∈ Icc 0 lbar) (hs : s ∈ Icc tlo thi)
    (hinvest : invest ≤ rentM G K C ((1 - s) * lam)) :
    capitalFloor G klo clo tlo thi lbar ≤ capIncome G K C lam s invest := by
  obtain ⟨hy0, hylo, -, -, -⟩ :=
    output_rent_uniform H hklo hclo htlo0 htlo hthi hwage hK hC hlam hs
  have hsl : s * lam ≤ thi * lbar :=
    mul_le_mul hs.2 hlam.2 hlam.1 (htlo0.trans htlo)
  have hcoeff : G.P.α - thi * lbar ≤ G.P.α - s * lam := by linarith
  have hprod : (G.P.α - thi * lbar) * YM G klo clo (worstTau tlo lbar)
      ≤ (G.P.α - s * lam) * YM G K C ((1 - s) * lam) :=
    mul_le_mul hcoeff hylo hy0.le (by linarith)
  have hdep : (1 - G.P.δ) * klo ≤ (1 - G.P.δ) * K :=
    mul_le_mul_of_nonneg_left hK.1 (sub_nonneg.mpr H.reg.δ_le_one)
  unfold capitalFloor capIncome
  linarith

end Uniform

/-- **The capacity floor (PROVED).** Investment at least the floor call
carries capacity out at or above `cl`, whatever split produced the
rent that pays for it. -/
theorem capacity_floor_le {bc dc C cl invest : ℝ} (hbc : 0 < bc)
    (hinvest : capacityBase bc dc C cl ≤ invest) :
    cl ≤ capNext dc bc C invest := by
  have hbase0 : 0 ≤ capacityBase bc dc C cl :=
    mul_nonneg hbc.le (le_max_left 0 _)
  have hinvest0 : 0 ≤ invest := hbase0.trans hinvest
  unfold capNext
  rcases le_total (cl - (1 - dc) * C) 0 with hle | hle
  · have hdiv : 0 ≤ invest / bc := div_nonneg hinvest0 hbc.le
    linarith
  · have hbase : capacityBase bc dc C cl = bc * (cl - (1 - dc) * C) := by
      unfold capacityBase
      rw [max_eq_right hle]
    rw [hbase] at hinvest
    have hdiv : cl - (1 - dc) * C ≤ invest / bc := by
      rw [le_div_iff₀ hbc]
      linarith [hinvest]
    linarith

section Combined

variable {G : HEcon I κ J} (H : HReg G)
  {klo khi clo chi lam lbar s tlo thi K C invest bc dc cl : ℝ}
include H

/-- **Capital and capacity floors uniform in the split (PROVED).** One
capital floor and one capacity floor serve every split in
`[tlo, thi]` and every levy up to `lbar`. The floor-rent condition is
read at the worst wage rate `(1 - tlo) * lbar`, where rent is least;
capital's levy share is read at `thi`, where it is largest. Investment
lies between the floor call and rent. -/
theorem floors_uniform_split [DecidableEq J] (hklo : 0 < klo) (hclo : 0 < clo)
    (htlo0 : 0 ≤ tlo) (htlo : tlo ≤ thi) (hthi : thi ≤ 1)
    (hwage : worstTau tlo lbar < 1 - G.P.α - G.P.γ)
    (hcap : thi * lbar < G.P.α)
    (hK : K ∈ Icc klo khi) (hC : C ∈ Icc clo chi)
    (hlam : lam ∈ Icc 0 lbar) (hs : s ∈ Icc tlo thi)
    (hbc : 0 < bc)
    (hfloor_rent : capacityBase bc dc C cl
      ≤ rentM G K C (worstTau tlo lbar))
    (hinvest_base : capacityBase bc dc C cl ≤ invest)
    (hinvest_rent : invest ≤ rentM G K C ((1 - s) * lam)) :
    YM G klo clo (worstTau tlo lbar) ≤ YM G K C ((1 - s) * lam) ∧
      rentM G K C (worstTau tlo lbar) ≤ rentM G K C ((1 - s) * lam) ∧
      capacityBase bc dc C cl ≤ rentM G K C ((1 - s) * lam) ∧
      capitalFloor G klo clo tlo thi lbar ≤ capIncome G K C lam s invest ∧
      cl ≤ capNext dc bc C invest := by
  obtain ⟨-, hylo, -, hrent, -⟩ :=
    output_rent_uniform H hklo hclo htlo0 htlo hthi hwage hK hC hlam hs
  exact ⟨hylo, hrent, hfloor_rent.trans hrent,
    capital_floor_le H hklo hclo htlo0 htlo hthi hwage hcap hK hC hlam hs
      hinvest_rent,
    capacity_floor_le hbc hinvest_base⟩

end Combined

/-- **Witness (PROVED).** In the existing two-worker economy at capital
one, capacity sixteen and levy one quarter, with ballot interval
`[1/16, 1/2]`, the uniform capital floor is `5 / 4`, capital income at
split `1/2` is `2`, and capacity carried out meets its floor `8`. -/
theorem floors_witness :
    capitalFloor witM 1 16 (1 / 16) (1 / 2) (1 / 4) = 5 / 4 ∧
      capitalFloor witM 1 16 (1 / 16) (1 / 2) (1 / 4)
        ≤ capIncome witM 1 16 (1 / 4) (1 / 2) 0 ∧
      capIncome witM 1 16 (1 / 4) (1 / 2) 0 = 2 ∧
      (8 : ℝ) ≤ capNext (1 / 2) 1 16 0 ∧
      YM witM 1 16 (worstTau (1 / 16) (1 / 4))
        ≤ YM witM 1 16 ((1 - 1 / 2) * (1 / 4)) := by
  obtain ⟨⟨-, -, hy1, hr1⟩, -, ⟨-, -, hy3⟩, -⟩ := market_witness
  have hbase : capacityBase 1 (1 / 2) 16 8 = 0 := by
    norm_num [capacityBase]
  have hrent0 : 0 ≤ rentM witM 1 16 (worstTau (1 / 16) (1 / 4)) := by
    have h := (output_rent_uniform witM_reg (G := witM) (klo := 1) (khi := 1)
      (clo := 16) (chi := 16) (lam := 1 / 4) (lbar := 1 / 4)
      (s := 1 / 16) (tlo := 1 / 16) (thi := 1 / 2) (K := 1) (C := 16)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [worstTau, witM, witH, witP])
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨by norm_num, le_rfl⟩ ⟨le_rfl, by norm_num⟩).2.2.2.2
    rwa [show (1 - 1 / 16 : ℝ) * (1 / 4) = worstTau (1 / 16) (1 / 4) by
      norm_num [worstTau]] at h
  obtain ⟨hylo, -, -, hcapfloor, hcapnext⟩ :=
    floors_uniform_split witM_reg (G := witM) (klo := 1) (khi := 1)
      (clo := 16) (chi := 16) (lam := 1 / 4) (lbar := 1 / 4)
      (s := 1 / 2) (tlo := 1 / 16) (thi := 1 / 2) (K := 1) (C := 16)
      (invest := 0) (bc := 1) (dc := 1 / 2) (cl := 8)
      one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [worstTau, witM, witH, witP])
      (by norm_num [witM, witH, witP])
      ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
      ⟨by norm_num, le_rfl⟩ ⟨by norm_num, le_rfl⟩
      one_pos (by rw [hbase]; exact hrent0)
      hbase.le (by
        rw [show (1 - 1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num, hr1])
  have hfloor : capitalFloor witM 1 16 (1 / 16) (1 / 2) (1 / 4) = 5 / 4 := by
    unfold capitalFloor worstTau
    rw [show (1 - 1 / 16 : ℝ) * (1 / 4) = 15 / 64 by norm_num, hy3]
    norm_num [witM, witH, witP]
  have hincome : capIncome witM 1 16 (1 / 4) (1 / 2) 0 = 2 := by
    unfold capIncome
    rw [show (1 - 1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num, hy1, hr1]
    norm_num [witM, witH, witP]
  exact ⟨hfloor, hcapfloor, hincome, hcapnext, hylo⟩

/-- **NEGATIVE: the floor cannot be read at `thi`.** Output at the
largest capital share is `12`, but output at the smallest is `6`, so a
floor read at `thi` fails at `tlo`. The worst split is binding. -/
theorem thi_floor_NEGATIVE :
    ¬ YM witM 1 16 ((1 - 1 / 2) * (1 / 4))
      ≤ YM witM 1 16 ((1 - 1 / 16) * (1 / 4)) := by
  obtain ⟨⟨-, -, hy1, -⟩, -, ⟨-, -, hy3⟩, -⟩ := market_witness
  rw [show (1 - 1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num,
    show (1 - 1 / 16 : ℝ) * (1 / 4) = 15 / 64 by norm_num, hy1, hy3]
  norm_num

/-- **NEGATIVE: drop investment at least the floor call.** With no
investment, capacity carried out stays below its floor. -/
theorem capacity_invest_NEGATIVE : ¬ (2 : ℝ) ≤ capNext 0 1 1 0 := by
  norm_num [capNext]

end CompleteLoopVoteLevyFloors

#print axioms CompleteLoopVoteLevyFloors.output_rent_uniform
#print axioms CompleteLoopVoteLevyFloors.capital_floor_le
#print axioms CompleteLoopVoteLevyFloors.capacity_floor_le
#print axioms CompleteLoopVoteLevyFloors.floors_uniform_split
#print axioms CompleteLoopVoteLevyFloors.floors_witness
#print axioms CompleteLoopVoteLevyFloors.thi_floor_NEGATIVE
#print axioms CompleteLoopVoteLevyFloors.capacity_invest_NEGATIVE
