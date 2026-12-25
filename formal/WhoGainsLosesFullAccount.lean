/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CompleteLoopVoteBallot

/-!
# Who gains and who loses from every levy split, with the full account

Reconciliation against main `49bf9c62`. Exact reuse, applied in proofs:
`CompleteLoopVoteBallot.payT_sub` already gives one household's gain
from moving the levy split `τ` to `τ'` at fixed output,
`(τ' - τ) * (lam * Y * (ℓ j - x j))`. The tree modules
(`CompleteLoopVoteTree.split_gain`, `CompleteLoopHoursVoteTree.splitT_gain`)
give the sign of a gain inside an equilibrium, one household at a time.
What none of them states is the full account: the gains of all
households together, and the exact sign classification for every split
pair, whatever rule picked the splits.

This module is only that remainder. The account is stated for a general
coefficient `c` and general labour and claim shares, then joined to the
core by `payT_sub` itself.

**Status: PARTIAL.** The levy split at fixed output and fixed coming
returns and wages is exact and complete: gains sum to zero when labour
shares and claim shares each sum to one (in the core,
`CompleteLoopVoteShares.claimShare_sum` and the `ℓ_sum` field), a
household gains exactly when its labour share exceeds its claim share
(for a move toward capital income with `lam * Y > 0`), and loses
exactly when the reverse holds. Not claimed, OPEN: the investment
share (`payI_le` is an inequality, not an account), hours following the
split, and later prices and votes answering to the change.
-/

namespace WhoGainsLosesFullAccount

open Finset
open CompleteLoopVoteEconomy CompleteLoopVoteBallot

noncomputable section

variable {I κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- One household's gain in the account: coefficient times labour share
minus claim share. -/
def gain (c : ℝ) (ℓ x : I → ℝ) (j : I) : ℝ := c * (ℓ j - x j)

/-- **The full account (PROVED).** All gains together are the
coefficient times total labour share minus total claim share. -/
theorem gain_total (c : ℝ) (ℓ x : I → ℝ) :
    ∑ j, gain c ℓ x j = c * ((∑ j, ℓ j) - ∑ j, x j) := by
  unfold gain
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]

/-- **Gains exactly offset losses (PROVED).** When labour shares and
claim shares each sum to one, the full account is zero: nobody's gain
is created from nothing, and every gain is some household's loss. -/
theorem gain_total_zero {c : ℝ} {ℓ x : I → ℝ}
    (hℓ : ∑ j, ℓ j = 1) (hx : ∑ j, x j = 1) :
    ∑ j, gain c ℓ x j = 0 := by
  rw [gain_total, hℓ, hx]
  norm_num

/-- **Who gains (PROVED).** With a positive coefficient, a household
gains exactly when its labour share exceeds its claim share. -/
theorem gain_pos_iff {c : ℝ} (hc : 0 < c) (ℓ x : I → ℝ) (j : I) :
    0 < gain c ℓ x j ↔ x j < ℓ j := by
  unfold gain
  rw [mul_pos_iff_of_pos_left hc, sub_pos]

/-- **Who loses (PROVED).** With a positive coefficient, a household
loses exactly when its claim share exceeds its labour share. -/
theorem gain_neg_iff {c : ℝ} (hc : 0 < c) (ℓ x : I → ℝ) (j : I) :
    gain c ℓ x j < 0 ↔ ℓ j < x j := by
  unfold gain
  rw [mul_neg_iff_of_pos_left hc, sub_neg]

/-- **Who is untouched (PROVED).** With a nonzero coefficient, a
household's gain is zero exactly when its two shares are equal. -/
theorem gain_eq_zero_iff {c : ℝ} (hc : c ≠ 0) (ℓ x : I → ℝ) (j : I) :
    gain c ℓ x j = 0 ↔ ℓ j = x j := by
  unfold gain
  rw [mul_eq_zero, sub_eq_zero]
  exact or_iff_right hc

/-- **The account is the core's gain (PROVED).** For every economy,
path, date and every pair of levy splits, whatever rule picked them,
one household's wealth gain is the account gain at coefficient
`(τ' - τ) * (lam * Y)`. Exact reuse of `payT_sub`. -/
theorem payT_gain_eq {E : VoteEcon I κ J} {z : Path} (t : ℕ) (τ τ' : ℝ)
    (j : I) :
    payT E z t τ' j - payT E z t τ j
      = gain ((τ' - τ) * (E.lam t * YV E z t)) E.ℓ (xV E z t) j := by
  rw [payT_sub]
  unfold gain dT
  ring

/-- **Full account in the core (PROVED).** For every pair of levy
splits, the wealth gains of all households sum to zero when labour
shares and claim shares each sum to one; and for a move with positive
coefficient, each household gains, loses or is untouched exactly as
its labour share compares with its claim share. -/
theorem full_account {E : VoteEcon I κ J} {z : Path} (t : ℕ) (τ τ' : ℝ)
    (hℓ : ∑ j, E.ℓ j = 1) (hx : ∑ j, xV E z t j = 1) :
    (∑ j, (payT E z t τ' j - payT E z t τ j)) = 0 ∧
      ∀ j, 0 < (τ' - τ) * (E.lam t * YV E z t) →
        ((0 < payT E z t τ' j - payT E z t τ j ↔ xV E z t j < E.ℓ j) ∧
          (payT E z t τ' j - payT E z t τ j < 0 ↔ E.ℓ j < xV E z t j) ∧
          (payT E z t τ' j - payT E z t τ j = 0 ↔ E.ℓ j = xV E z t j)) := by
  refine ⟨?_, fun j hc => ?_⟩
  · rw [Finset.sum_congr rfl fun j _ => payT_gain_eq t τ τ' j]
    exact gain_total_zero hℓ hx
  · rw [payT_gain_eq t τ τ' j]
    exact ⟨gain_pos_iff hc E.ℓ (xV E z t) j,
      gain_neg_iff hc E.ℓ (xV E z t) j,
      gain_eq_zero_iff hc.ne' E.ℓ (xV E z t) j⟩

/-- **Witness (PROVED).** Two households, labour shares `3/4` and
`1/4`, claim shares `1/4` and `3/4`, coefficient `2`: the first gains
`1`, the second loses `1`, and the full account is zero. -/
theorem witness_two_households :
    gain 2 ![3 / 4, 1 / 4] ![1 / 4, 3 / 4] 0 = 1 ∧
      gain 2 ![3 / 4, 1 / 4] ![1 / 4, 3 / 4] 1 = -1 ∧
      (∑ j : Fin 2, gain 2 ![3 / 4, 1 / 4] ![1 / 4, 3 / 4] j) = 0 ∧
      (0 : ℝ) < gain 2 ![3 / 4, 1 / 4] ![1 / 4, 3 / 4] 0 := by
  have htotal : (∑ j : Fin 2, gain 2 ![3 / 4, 1 / 4] ![1 / 4, 3 / 4] j)
      = 0 :=
    gain_total_zero (by norm_num [Fin.sum_univ_two])
      (by norm_num [Fin.sum_univ_two])
  have hpos : (0 : ℝ) < gain 2 ![3 / 4, 1 / 4] ![1 / 4, 3 / 4] 0 :=
    (gain_pos_iff (by norm_num) _ _ 0).2 (by norm_num)
  exact ⟨by norm_num [gain], by norm_num [gain], htotal, hpos⟩

/-- **NEGATIVE (PROVED).** Drop the claim shares summing to one:
claim shares `1/4` and `1/4` against labour shares `3/4` and `1/4`,
coefficient `2`. The full account is `1`, not zero; the missing claim
share is exactly the unaccounted gain. And with a negative
coefficient the sign classification reverses: the household with
labour share above claim share loses. -/
theorem account_NEGATIVE :
    (∑ j : Fin 2, gain 2 ![3 / 4, 1 / 4] ![1 / 4, 1 / 4] j) = 1 ∧
      gain (-2) ![3 / 4, 1 / 4] ![1 / 4, 3 / 4] 0 < 0 := by
  constructor
  · rw [gain_total]
    norm_num [Fin.sum_univ_two]
  · norm_num [gain]

end

end WhoGainsLosesFullAccount

#print axioms WhoGainsLosesFullAccount.gain_total_zero
#print axioms WhoGainsLosesFullAccount.full_account
#print axioms WhoGainsLosesFullAccount.witness_two_households
#print axioms WhoGainsLosesFullAccount.account_NEGATIVE
