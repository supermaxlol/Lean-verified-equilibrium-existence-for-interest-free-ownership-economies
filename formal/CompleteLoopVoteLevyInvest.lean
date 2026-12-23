/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopVoteLevyTree

/-!
# The investment ballot when rent responds to the levy split

**Status: PARTIAL / OPEN.** This file adds the investment ballot to the
split-dependent tree data of `CompleteLoopVoteLevyTree`: the most that
can be invested at a node is capped by the compute rent recomputed at
the voted split (`rnS`), and by next-node compute demand at the
split-dependent production (`prodAt`). It proves the ballot arithmetic:
bounds, the exact finite difference in the investment share, monotonicity
and strictness, the capacity carried out, continuity in the share, and
that the rent cap itself does not fall when the split moves toward
capital. It does not prove finite-tree or infinite-horizon existence,
household optimality, or that no decisive coalition gains from another
investment share. Those remain **OPEN**, together with the smoothed
majority limit for the investment ballot.

- `invBase`, `invTop`, `invSp`, `invCapTh`, `yInvSplit`: the
  split-dependent analogues of `baseN`, `topN`, `spN`, `capTh`, `yInv`.
  Child incomes in `yInvSplit` are recomputed at each child's own split.
- `invSp_bounds`, `invSp_sub`, `invSp_mono`, `invSp_strict` (**PROVED**).
- `rentAt_mono_split` (**PROVED**): moving the split toward capital
  never lowers the rent that caps investment.
- `invSp_witness` (**PROVED**): a node with a positive investment range
  invests strictly more at a higher share.
- `invSp_flat_NEGATIVE` (**PROVED**): when the rent cap binds at the
  floor, so top equals base, the investment share changes nothing.
-/

namespace CompleteLoopVoteLevyInvest

open Finset
open CompleteLoopHours CompleteLoopHoursMarket CompleteLoopVoteLevyHours
  CompleteLoopVoteLevyTree CompleteLoopVoteTree CompleteLoopTree

variable {I κ J Nd : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

section Ballot

variable (V : STree Nd I κ J) (z : Plan Nd)

/-- Another date can follow the node. -/
def invInner (n : Nd) : Prop := ∃ k, V.tr.par k = some n

/-- The first call on split-dependent rent: keeping capacity at its floor. -/
noncomputable def invBase (n : Nd) : ℝ :=
  V.bc * max 0 (V.cl n - (1 - V.dc) * capS V z n)

/-- The most useful investment at the voted split: at most the rent
recomputed at that split, and never beyond next-node compute demand
under the split-dependent production. -/
noncomputable def invTop (n : Nd) : ℝ :=
  min (rnS V z n)
    (V.bc * max 0 ((prodAt V.toSData (V.lam n) (z n 2)).D (z n 0)
      - (1 - V.dc) * capS V z n))

open Classical in
/-- Investment at a node when the voted investment share is `θ`.
Nothing is invested at a last date. -/
noncomputable def invSp (n : Nd) (θ : ℝ) : ℝ :=
  if invInner V n then invBase V z n + θ * (invTop V z n - invBase V z n) else 0

/-- Capacity carried out of `n` at investment share `θ`. -/
noncomputable def invCapTh (n : Nd) (θ : ℝ) : ℝ :=
  (1 - V.dc) * capS V z n + invSp V z n θ / V.bc

/-- Household income at node `k` if capacity there were `C`, with output
and rent recomputed at that node's own voted split. -/
noncomputable def invInc [Fintype Nd] (a : I → Nd → ℝ) (j : I) (k : Nd) (C : ℝ) : ℝ :=
  xS V z a k j * ((V.G.P.α - z k 2 * V.lam k)
      * out V.G (kS V z k) C (V.lam k) (z k 2)
    + rentAt V.G (kS V z k) C (V.lam k) (z k 2))
  + ell V.G j * ((1 - V.G.P.α - V.G.P.γ - tau (V.lam k) (z k 2))
      * out V.G (kS V z k) C (V.lam k) (z k 2) / (1 + V.G.ψ))

open Classical in
/-- **Incomes when the investment share at `n` becomes `θ`, recomputed.**
Owners pay the change at `n` out of the split-dependent rent; child
incomes move through the capacity carried out, with their own output,
rent and hours recomputed at their own splits. -/
noncomputable def yInvSplit [Fintype Nd] (a : I → Nd → ℝ) (n : Nd) (θ : ℝ) (j : I) (k : Nd) : ℝ :=
  (numsS V z).2 j k
    + ((if k = n then xS V z a n j * (investS V z n - invSp V z n θ) else 0)
      + if V.tr.par k = some n then
          invInc V z a j k (invCapTh V z n θ)
            - invInc V z a j k (invCapTh V z n (z n 3))
        else 0)

theorem invTop_le_rent (n : Nd) : invTop V z n ≤ rnS V z n :=
  min_le_left _ _

theorem invSp_of_inner {n : Nd} (hi : invInner V n) (θ : ℝ) :
    invSp V z n θ = invBase V z n + θ * (invTop V z n - invBase V z n) := by
  unfold invSp
  exact ite_eq_left hi

theorem invSp_of_not_inner {n : Nd} (hi : ¬ invInner V n) (θ : ℝ) :
    invSp V z n θ = 0 := by
  unfold invSp
  exact ite_eq_right hi

/-- **Investment bounds (PROVED).** Under the floor-rent condition that
the base does not exceed the split-dependent top, investment at any
share in the ballot never exceeds the rent at the voted split, and at an
inner node it lies between base and top. -/
theorem invSp_bounds {n : Nd} {θ : ℝ} (hbase : invBase V z n ≤ invTop V z n)
    (hrent : 0 ≤ rnS V z n) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    invSp V z n θ ≤ rnS V z n ∧
      (invInner V n → invBase V z n ≤ invSp V z n θ ∧ invSp V z n θ ≤ invTop V z n) := by
  by_cases hi : invInner V n
  · rw [invSp_of_inner V z hi]
    have h5 := mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.mpr hbase)
    have h4 := mul_nonneg hθ.1 (sub_nonneg.mpr hbase)
    refine ⟨by linarith [invTop_le_rent V z n], fun _ => ⟨by linarith, by linarith⟩⟩
  · rw [invSp_of_not_inner V z hi]
    exact ⟨hrent, fun hh => absurd hh hi⟩

/-- **The exact investment-ballot difference (PROVED).** At an inner
node, changing the share from `θ` to `θ'` changes investment by the
share change times the investment range, where the top of the range is
capped by rent recomputed at the voted split. -/
theorem invSp_sub {n : Nd} (hi : invInner V n) (θ θ' : ℝ) :
    invSp V z n θ' - invSp V z n θ
      = (θ' - θ) * (invTop V z n - invBase V z n) := by
  rw [invSp_of_inner V z hi, invSp_of_inner V z hi]
  ring

/-- **A higher investment share never invests less (PROVED)** when the
base does not exceed the split-dependent top. -/
theorem invSp_mono {n : Nd} {θ θ' : ℝ} (hbase : invBase V z n ≤ invTop V z n)
    (hθ : θ ≤ θ') : invSp V z n θ ≤ invSp V z n θ' := by
  by_cases hi : invInner V n
  · have h := invSp_sub V z hi θ θ'
    have hnn : 0 ≤ (θ' - θ) * (invTop V z n - invBase V z n) :=
      mul_nonneg (sub_nonneg.mpr hθ) (sub_nonneg.mpr hbase)
    linarith
  · rw [invSp_of_not_inner V z hi, invSp_of_not_inner V z hi]

/-- **A higher investment share invests strictly more (PROVED)** at an
inner node with a positive investment range. -/
theorem invSp_strict {n : Nd} {θ θ' : ℝ} (hi : invInner V n)
    (hrange : invBase V z n < invTop V z n) (hθ : θ < θ') :
    invSp V z n θ < invSp V z n θ' := by
  have h := invSp_sub V z hi θ θ'
  have hpos : 0 < (θ' - θ) * (invTop V z n - invBase V z n) :=
    mul_pos (sub_pos.mpr hθ) (sub_pos.mpr hrange)
  linarith

/-- **Capacity carried out moves by the investment change over the
build cost (PROVED).** -/
theorem invCapTh_sub {n : Nd} (hi : invInner V n) (θ θ' : ℝ) :
    invCapTh V z n θ' - invCapTh V z n θ
      = (θ' - θ) * (invTop V z n - invBase V z n) / V.bc := by
  unfold invCapTh
  rw [← invSp_sub V z hi θ θ']
  ring

/-- **Investment is continuous in the voted share (PROVED).** -/
theorem continuous_invSp (n : Nd) : Continuous fun θ => invSp V z n θ := by
  by_cases hi : invInner V n
  · simp only [invSp_of_inner V z hi]
    fun_prop
  · simp only [invSp_of_not_inner V z hi]
    exact continuous_const

/-- **Capacity carried out is continuous in the voted share (PROVED).** -/
theorem continuous_invCapTh (n : Nd) : Continuous fun θ => invCapTh V z n θ := by
  unfold invCapTh
  exact continuous_const.add ((continuous_invSp V z n).div_const _)

/-- **Witness (PROVED).** At an inner node whose split-dependent rent
cap leaves a positive investment range, the full share invests strictly
more than the zero share, and capacity carried out is strictly higher
when the build cost is positive. -/
theorem invSp_witness {n : Nd} (hi : invInner V n)
    (hrange : invBase V z n < invTop V z n) (hbc : 0 < V.bc) :
    invSp V z n 0 < invSp V z n 1 ∧ invCapTh V z n 0 < invCapTh V z n 1 := by
  refine ⟨invSp_strict V z hi hrange one_pos, ?_⟩
  have h := invCapTh_sub V z hi 0 1
  have hpos : 0 < (1 - 0 : ℝ) * (invTop V z n - invBase V z n) / V.bc :=
    div_pos (mul_pos (sub_pos.mpr one_pos) (sub_pos.mpr hrange)) hbc
  linarith

/-- **NEGATIVE: drop the positive investment range.** When the
split-dependent rent cap binds at the floor, so top equals base, the
investment share changes nothing at an inner node. -/
theorem invSp_flat_NEGATIVE {n : Nd} (hi : invInner V n)
    (hflat : invTop V z n = invBase V z n) (θ θ' : ℝ) :
    invSp V z n θ' = invSp V z n θ := by
  have h := invSp_sub V z hi θ θ'
  rw [hflat] at h
  simp at h
  linarith

end Ballot

section RentCap

variable {G : HEcon I κ J} (H : HReg G) {K C lam s s' : ℝ}
include H

/-- **The rent cap never falls when the split moves toward capital
(PROVED).** A higher capital share lowers the wage levy rate, raises
output and hours, and the compute rent that caps investment does not
fall. This is the split dependence the old fixed-production `topN`
could not express. -/
theorem rentAt_mono_split [DecidableEq J] (hK : 0 < K) (hC : 0 < C)
    (hlam : 0 < lam) (hs : s < s') (hs' : s' ≤ 1)
    (hroom : tau lam s < 1 - G.P.α - G.P.γ) :
    rentAt G K C lam s ≤ rentAt G K C lam s' := by
  have htau' : 0 ≤ tau lam s' := mul_nonneg (by linarith) hlam.le
  have htau : tau lam s' < tau lam s := by
    unfold tau
    exact mul_lt_mul_of_pos_right (by linarith) hlam
  exact (levy_moves_hours H hK hC htau' htau hroom).2.2.2

/-- **The rent share available for investment is continuous in the
split (PROVED)** on any ballot interval leaving positive net wages, for
a fixed investment share. -/
theorem continuousOn_rent_share {lo hi θ : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hlam : 0 ≤ lam) (hhi : hi ≤ 1)
    (hroom : tau lam lo < 1 - G.P.α - G.P.γ) :
    ContinuousOn (fun s => θ * rentAt G K C lam s) (Set.Icc lo hi) :=
  continuousOn_const.mul (continuousOn_rent H hK hC hlam hhi hroom)

/-- **NEGATIVE: drop the positive levy.** With no levy, the rent cap
does not respond to the split at all. -/
theorem rentAt_no_levy_NEGATIVE {G : HEcon I κ J} {K C s s' : ℝ} :
    rentAt G K C 0 s = rentAt G K C 0 s' := by
  simp [rentAt, tau]

end RentCap

end CompleteLoopVoteLevyInvest

#print axioms CompleteLoopVoteLevyInvest.invSp_bounds
#print axioms CompleteLoopVoteLevyInvest.invSp_sub
#print axioms CompleteLoopVoteLevyInvest.invSp_mono
#print axioms CompleteLoopVoteLevyInvest.invSp_strict
#print axioms CompleteLoopVoteLevyInvest.invCapTh_sub
#print axioms CompleteLoopVoteLevyInvest.continuous_invSp
#print axioms CompleteLoopVoteLevyInvest.invSp_witness
#print axioms CompleteLoopVoteLevyInvest.invSp_flat_NEGATIVE
#print axioms CompleteLoopVoteLevyInvest.rentAt_mono_split
#print axioms CompleteLoopVoteLevyInvest.continuousOn_rent_share
#print axioms CompleteLoopVoteLevyInvest.rentAt_no_levy_NEGATIVE
