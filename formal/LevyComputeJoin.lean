/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopComputeRent

/-!
# A levy on the compute rent, split from what claims keep

`CompleteLoopComputeRent` proves the rent when compute capacity binds
(`rent_eq_max`, `rent_nonneg`, `rent_le`, `rent_mono`) and names what
it does not do: the rent is collected as capital income, but no levy
is taken from it and no vote sets one. The levy files
(`CompleteLoopAmendSize`, `CompleteLoopOutcomes`) split a levy between
claims and wages, but not on this rent. This file joins the two legs
only: a levy at rate `τ` on the rent, and what claims keep.

**Reuse audit.** Imported and applied in-proof:
`CompleteLoopComputeRent.rent_nonneg`, `rent_le`, `rent_mono` and
`rent_witness`. Nothing landed is reproved.

**Headline.** `levy_add_kept`: levy plus kept is the whole rent, for
every rate. `levy_nonneg`, `kept_nonneg`: at `0 ≤ τ ≤ 1` neither
part is negative. `levy_le_share`: the levy never exceeds compute's
share of rationed output. `levy_mono`: at a fixed rate the levy
never falls as capital grows.

**NEGATIVE.** `over_levy_NEGATIVE`: dropping `τ ≤ 1`, at rate `2` in
the witness economy what claims keep is negative. The bound on the
rate is what keeps the split a split.

**Non-vacuity.** `witness_concrete`: at rate `1 / 2` in the witness
economy the levy is zero at capital `1`, positive at capital `256`,
and levy plus kept is the rent there.

**Supplied vs derived.** The rate `τ` is supplied, not voted on.
An equilibrium in which the vote sets `τ` on the rent inside the
vote tree, and households foresee it, remains **OPEN**.

**Status: PARTIAL.** The split arithmetic on the proved rent is exact
as stated; the voted-rate equilibrium is not claimed.
-/

namespace LevyComputeJoin

open DatedJointExistence EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopJoins CompleteLoopRationed

variable {I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J] [DecidableEq J]
variable {P : CanonicalPrimitives I κ J}

/-- The levy taken from the compute rent at rate `τ`. -/
noncomputable def levyOnRent (τ : ℝ) (P : CanonicalPrimitives I κ J)
    (K : ℝ) : ℝ :=
  τ * rent P K

/-- What claims keep of the compute rent after the levy at rate `τ`. -/
noncomputable def keptRent (τ : ℝ) (P : CanonicalPrimitives I κ J)
    (K : ℝ) : ℝ :=
  (1 - τ) * rent P K

/-- **The split is the whole rent**, at every rate. -/
theorem levy_add_kept (τ K : ℝ) :
    levyOnRent τ P K + keptRent τ P K = rent P K := by
  unfold levyOnRent keptRent; ring

/-- At a rate between `0` and `1` the levy is never negative. -/
theorem levy_nonneg (hP : Regular P) (hαγ : P.α + P.γ < 1) {τ K : ℝ} (hτ : 0 ≤ τ)
    (hK : 0 < K) : 0 ≤ levyOnRent τ P K :=
  mul_nonneg hτ (CompleteLoopComputeRent.rent_nonneg hP hαγ hK)

/-- At a rate at most `1` what claims keep is never negative. -/
theorem kept_nonneg (hP : Regular P) (hαγ : P.α + P.γ < 1) {τ K : ℝ} (hτ : τ ≤ 1)
    (hK : 0 < K) : 0 ≤ keptRent τ P K :=
  mul_nonneg (by linarith) (CompleteLoopComputeRent.rent_nonneg hP hαγ hK)

/-- The levy never exceeds compute's share of rationed output. -/
theorem levy_le_share (hP : Regular P) (hαγ : P.α + P.γ < 1) {τ K : ℝ} (hτ0 : 0 ≤ τ)
    (hτ1 : τ ≤ 1) (hK : 0 < K) :
    levyOnRent τ P K ≤ P.γ * outR P K := by
  have hr := CompleteLoopComputeRent.rent_nonneg hP hαγ hK
  have hle := CompleteLoopComputeRent.rent_le hP hαγ hK
  unfold levyOnRent
  calc τ * rent P K ≤ 1 * rent P K :=
        mul_le_mul_of_nonneg_right hτ1 hr
    _ = rent P K := one_mul _
    _ ≤ P.γ * outR P K := hle

/-- At a fixed nonnegative rate the levy never falls as capital grows. -/
theorem levy_mono (hP : Regular P) (hαγ : P.α + P.γ < 1) {τ K K' : ℝ} (hτ : 0 ≤ τ)
    (hK : 0 < K) (hKK : K ≤ K') :
    levyOnRent τ P K ≤ levyOnRent τ P K' :=
  mul_le_mul_of_nonneg_left
    (CompleteLoopComputeRent.rent_mono hP hαγ hK hKK) hτ

/-- **Non-vacuity.** At rate `1 / 2` in the witness economy the levy
is zero at capital `1`, positive at capital `256`, and the split
adds back to the rent. -/
theorem witness_concrete :
    levyOnRent (1 / 2) witY 1 = 0 ∧ 0 < levyOnRent (1 / 2) witY 256 ∧
      levyOnRent (1 / 2) witY 256 + keptRent (1 / 2) witY 256
        = rent witY 256 := by
  refine ⟨?_, ?_, levy_add_kept (P := witY) (1 / 2) 256⟩
  · unfold levyOnRent; rw [CompleteLoopComputeRent.rent_witness.1]; ring
  · unfold levyOnRent
    exact mul_pos (by norm_num) CompleteLoopComputeRent.rent_witness.2.1

/-- **NEGATIVE.** Dropping `τ ≤ 1`: at rate `2` in the witness
economy what claims keep is negative, so the split is no longer a
split of the rent. -/
theorem over_levy_NEGATIVE : keptRent 2 witY 256 < 0 := by
  unfold keptRent
  have h := CompleteLoopComputeRent.rent_witness.2.1
  nlinarith

end LevyComputeJoin

#print axioms LevyComputeJoin.levy_add_kept
#print axioms LevyComputeJoin.levy_le_share
#print axioms LevyComputeJoin.witness_concrete
#print axioms LevyComputeJoin.over_levy_NEGATIVE
