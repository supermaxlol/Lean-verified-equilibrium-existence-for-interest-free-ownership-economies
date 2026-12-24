/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AccessRentMechanics1867

/-!
# The price of access: who sets it, what it takes, and what caps it

Stage 1867 has a rent of fee less cost, times users, with all three given. Here users
answer to the fee and the owner of the gate sets it. The rent of Stage 1867 is read off
at the end.

`DiscriminationRent` and `VerificationMonopolyRent` take the number served as given, so
the answer of users to the fee is worked out here.

## Results

- `best_fee` (**PROVED**): with `a - b f` users at fee `f` and cost `k` each, the owner's
  best fee is `(a / b + k) / 2`, above cost whenever anyone would pay more than cost.
- `loss_is_half` (**PROVED**): the users who are priced out lose exactly half of what the
  owner takes, over and above what the owner takes from those who pay.
- `rival_caps` (**PROVED**): a second route at cost `k'` caps the fee at `k'`. When `k'`
  is the owner's own cost, the rent is zero and nobody who values access above cost is
  shut out.

## Witness and NEGATIVE

- `fee_witness`: ten users at no fee, one fewer for each unit, cost 2. The fee is 6, four
  users pay, the rent is 16, and the loss of the others is 8.
- `given_users_NEGATIVE`: with the number of users given, as in Stage 1867, the rent has
  no best fee: a higher one always takes more.

## Limits

- Users in a straight line, and one fee for all.
- A second route is a real one: `RoutesUnderOneHand` says when it is under another hand.
-/

namespace PriceOfAccess

open InstitutionalAccessControl

/-- What the owner of the gate takes over cost at fee `f`. -/
noncomputable def rent (a b k f : ℝ) : ℝ := (f - k) * (a - b * f)

/-- The best fee. -/
noncomputable def fee (a b k : ℝ) : ℝ := (a / b + k) / 2

/-- What the users gain at fee `f` over paying what access is worth to them: the triangle
under the line of users. -/
noncomputable def gain (a b f : ℝ) : ℝ := (a - b * f) ^ 2 / (2 * b)

/-- **The fee the owner sets (PROVED).** No other fee takes as much. When some would pay
more than cost, the fee is above cost, some still pay, and the rent is above zero. -/
theorem best_fee {a b k : ℝ} (hb : 0 < b) :
    (∀ f, rent a b k f ≤ rent a b k (fee a b k)) ∧
    (∀ f, rent a b k f = rent a b k (fee a b k) → f = fee a b k) ∧
    (b * k < a → k < fee a b k ∧ 0 < a - b * fee a b k ∧ 0 < rent a b k (fee a b k)) := by
  have key : ∀ f, rent a b k (fee a b k) - rent a b k f = b * (f - fee a b k) ^ 2 := by
    intro f; unfold rent fee; field_simp; ring
  refine ⟨fun f => ?_, fun f hf => ?_, fun h => ?_⟩
  · have := mul_nonneg hb.le (sq_nonneg (f - fee a b k)); linarith [key f]
  · have := key f
    rw [hf, sub_self, eq_comm, mul_eq_zero, or_iff_right hb.ne', sq_eq_zero_iff] at this
    linarith
  · have h1 : k < a / b := by rw [lt_div_iff₀ hb]; linarith
    have h2 : k < fee a b k := by unfold fee; linarith
    have h3 : 0 < a - b * fee a b k := by
      have : b * fee a b k = (a + b * k) / 2 := by unfold fee; field_simp
      rw [this]; linarith
    exact ⟨h2, h3, mul_pos (sub_pos.2 h2) h3⟩

/-- **What the shut out lose (PROVED).** Compare the best fee with a fee at cost. The
users lose what the owner takes and half as much again. That half goes to nobody. -/
theorem loss_is_half {a b k : ℝ} (hb : 0 < b) :
    gain a b k - gain a b (fee a b k) - rent a b k (fee a b k) = rent a b k (fee a b k) / 2 := by
  unfold gain rent fee; field_simp; ring

/-- Users go where access is cheaper. With a second route at `k'` nobody pays more than
`k'` here. -/
noncomputable def rentWith (a b k k' f : ℝ) : ℝ := if f ≤ k' then rent a b k f else 0

/-- **A second route caps the fee (PROVED).** Let the second route cost between the
owner's cost and the fee the owner would set alone. Then the best fee is `k'`. When
`k'` is the owner's cost, the rent is zero. -/
theorem rival_caps {a b k k' : ℝ} (hb : 0 < b) (h1 : k ≤ k') (h2 : k' ≤ fee a b k) :
    (∀ f, rentWith a b k k' f ≤ rentWith a b k k' k') ∧ (k' = k → rentWith a b k k' k' = 0) := by
  have e : b * fee a b k = (a + b * k) / 2 := by unfold fee; field_simp
  have h3 : b * k' ≤ (a + b * k) / 2 := e ▸ mul_le_mul_of_nonneg_left h2 hb.le
  have h4 : 0 ≤ a - b * k' := by nlinarith [mul_le_mul_of_nonneg_left h1 hb.le]
  refine ⟨fun f => ?_, fun h => by simp [rentWith, rent, h]⟩
  unfold rentWith
  rw [ite_eq_left le_rfl]
  split_ifs with hf
  · have : rent a b k k' - rent a b k f = (k' - f) * (a + b * k - b * (k' + f)) := by
      unfold rent; ring
    have h5 : 0 ≤ a + b * k - b * (k' + f) := by
      nlinarith [mul_le_mul_of_nonneg_left hf hb.le]
    linarith [mul_nonneg (sub_nonneg.2 hf) h5]
  · exact mul_nonneg (sub_nonneg.2 h1) h4

/-- **Witness (PROVED).** The numbers of the header, and the rent of Stage 1867 with that
fee, that cost and those users. A second route at cost brings it to zero. -/
theorem fee_witness : fee 10 1 2 = 6 ∧ (10 : ℝ) - 1 * 6 = 4 ∧ rent 10 1 2 6 = 16 ∧
    gain 10 1 2 - gain 10 1 6 - rent 10 1 2 6 = 8 ∧ accessRent ⟨6, 2, 4, true, false⟩ = 16 ∧
    rentWith 10 1 2 2 2 = 0 := by
  refine ⟨by norm_num [fee], by norm_num, by norm_num [rent], by norm_num [gain, rent], by decide,
    by norm_num [rentWith, rent]⟩

/-- **NEGATIVE: users who do not answer (PROVED).** In Stage 1867 the number of users is
given. Then for every fee above cost a higher one takes more, so no fee is best, and
the model cannot say what access costs. -/
theorem given_users_NEGATIVE (c u : ℕ) (hu : 0 < u) (f : ℕ) (hf : c ≤ f) :
    accessRent ⟨f, c, u, true, false⟩ < accessRent ⟨f + 1, c, u, true, false⟩ := by
  simp only [accessRent, rentPerUser, and_self, ite_true]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hu

end PriceOfAccess

#print axioms PriceOfAccess.best_fee
#print axioms PriceOfAccess.loss_is_half
#print axioms PriceOfAccess.rival_caps
#print axioms PriceOfAccess.fee_witness
#print axioms PriceOfAccess.given_users_NEGATIVE
