/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import CompleteLoopClaims

/-!
# The claim price when people differ, and when capital cannot be turned back

Reconciliation against main `49bf9c62`. `CorePartPrices` prices a claim
on one sector's stock against another's and leaves two limits open:
people alike in proportion, and a price for one date ahead because at
the next date capital moves freely again, so capital that cannot be
moved or turned back, where a gain on a claim lasts, is OPEN there.
Exact reuse, applied in proofs: `CompleteLoopClaims.book_value_exact`
(no outside income, the date market clears exactly at book value),
`one_owner_price` (with a positive next-date income floor, one owner's
market price is `g β W / (ι + g β W)`), and
`exchange_not_book_value_NEGATIVE` (that price is below book value).

This module is only the two-date remainder those theorems settle.
People differing in patience and wealth do not by themselves move the
price: with no outside income the market still clears exactly at book
value, for any differing patience and wealth. What moves the price is
outside income at the next date: then each owner's own market price
rises strictly with patience, so no one price is every owner's price,
and every such price is below book value. Read as capital that cannot
be turned back at book value, the shortfall `1 - price` is exactly
`ι / (ι + g β W)`, above zero, and it lasts: there is no conversion at
book value to recover it. At the boundary with no outside income the
shortfall is zero and book value returns.

**Status: PARTIAL.** This is the two-date claim market of
`CompleteLoopClaims`, not the sector parts of `CorePartPrices` with
differing people, and not irreversible sector capital inside the vote
core; both remain OPEN. A joint price formula for many differing
owners with outside income is also OPEN: `date_market_exists` gives
existence there, not a formula.
-/

namespace ClaimPriceDifferIrreversible

open Finset
open OwnershipCRRA OwnershipPositive OwnershipMarginal
open CompleteLoopClaims

noncomputable section

/-- One owner's market price with next-date income floor `ι`:
`CompleteLoopClaims.one_owner_price` identifies every equilibrium
price of that owner's market with this number. -/
def priceOf (β g ι W : ℝ) : ℝ := g * β * W / (ι + g * β * W)

/-- **People differ, no outside income: book value stands (PROVED).**
For any finite set of owners with patience in `(0,1)` and positive
wealth, however they differ, and any positive payoff, the date market
clears exactly at book value and at no other price, and at book value
each owner's demand is the claims it holds. Exact reuse of
`book_value_exact`. -/
theorem differ_no_outside_income_book {H : Type*} [Fintype H] [Nonempty H]
    (β W : H → ℝ) (g : ℝ) (hβ : ∀ i, 0 < β i) (hβ1 : ∀ i, β i < 1)
    (hW : ∀ i, 0 < W i) (hg : 0 < g) :
    (∀ q, 0 < q → ((∑ i, demand β W q i = ∑ i, β i * W i) ↔ q = 1)) ∧
      ∀ i, demand β W 1 i = β i * W i :=
  ⟨(book_value_exact β W g hβ hβ1 hW hg).1,
    (book_value_exact β W g hβ hβ1 hW hg).2.1⟩

/-- **The price with outside income is below book value (PROVED).** -/
theorem priceOf_lt_one {β g ι W : ℝ} (hβ : 0 < β) (hg : 0 < g)
    (hι : 0 < ι) (hW : 0 < W) : priceOf β g ι W < 1 := by
  have hx : 0 < g * β * W := mul_pos (mul_pos hg hβ) hW
  unfold priceOf
  rw [div_lt_one (by linarith)]
  linarith

/-- **People differ, with outside income: the price moves (PROVED).**
At the same payoff, income floor and wealth, a more patient owner's
market price is strictly higher. So no single price is every owner's
price once people differ and next-date outside income is positive. -/
theorem priceOf_strictMono {β₁ β₂ g ι W : ℝ} (hβ : 0 < β₁)
    (hββ : β₁ < β₂) (hg : 0 < g) (hι : 0 < ι) (hW : 0 < W) :
    priceOf β₁ g ι W < priceOf β₂ g ι W := by
  have h1 : 0 < ι + g * β₁ * W :=
    add_pos hι (mul_pos (mul_pos hg hβ) hW)
  have h2 : 0 < ι + g * β₂ * W :=
    add_pos hι (mul_pos (mul_pos hg (hβ.trans hββ)) hW)
  unfold priceOf
  rw [div_lt_div_iff h1 h2]
  have hpos : 0 < g * W * ι * (β₂ - β₁) :=
    mul_pos (mul_pos (mul_pos hg hW) hι) (sub_pos.mpr hββ)
  nlinarith [hpos]

/-- **Every equilibrium price is `priceOf` (PROVED).** Exact reuse of
`one_owner_price`, restated at the named price. -/
theorem equilibrium_price_eq {β g ι W : ℝ} (hβ : 0 < β) (hβ1 : β < 1)
    (hg : 0 < g) (hι : 0 < ι) (hW : 0 < W) {q : Unit → ℝ}
    {c : Unit → ℝ} {a : Unit → Unit → ℝ}
    (hE : IsEquilibrium (fun _ => ownerData β g ι hβ hβ1 hg hι)
      (fun _ => (1 - β) * W) (fun _ _ => β * W) (fun _ => β * W) q c a) :
    q () = priceOf β g ι W :=
  one_owner_price hβ hβ1 hg hι hW hE

/-- **Capital that cannot be turned back: the shortfall lasts
(PROVED).** The gap between book value and the market price is
exactly `ι / (ι + g β W)`, above zero. A holder who paid book value
and cannot convert the claim back into goods at book value carries
exactly this loss per claim; nothing in the two-date market returns
it. -/
theorem shortfall_eq {β g ι W : ℝ} (hβ : 0 < β) (hg : 0 < g)
    (hι : 0 < ι) (hW : 0 < W) :
    1 - priceOf β g ι W = ι / (ι + g * β * W) ∧
      0 < 1 - priceOf β g ι W := by
  have hx : 0 < g * β * W := mul_pos (mul_pos hg hβ) hW
  have hden : (ι + g * β * W) ≠ 0 := (add_pos hι hx).ne'
  refine ⟨?_, ?_⟩
  · unfold priceOf
    field_simp
    ring
  · have := priceOf_lt_one hβ hg hι hW
    linarith

/-- **Witness (PROVED).** Two owners who differ, patience `1/4` and
`1/2`, wealth `100` and `300`, payoff `1`: with no outside income
their market clears exactly at book value. With income floor `1` and
wealth `1`, their own market prices are `1/5` and `1/3`, both below
book value, and the more patient owner's is higher. -/
theorem witness_differ :
    (∀ q, 0 < q →
      ((∑ i, demand ![1 / 4, 1 / 2] ![100, 300] q i
        = ∑ i, ![1 / 4, 1 / 2] i * ![100, 300] i) ↔ q = 1)) ∧
      priceOf (1 / 4) 1 1 1 = 1 / 5 ∧
      priceOf (1 / 2) 1 1 1 = 1 / 3 ∧
      priceOf (1 / 4) 1 1 1 < priceOf (1 / 2) 1 1 1 ∧
      priceOf (1 / 2) 1 1 1 < 1 := by
  refine ⟨?_, by norm_num [priceOf], by norm_num [priceOf], ?_, ?_⟩
  · exact (differ_no_outside_income_book ![1 / 4, 1 / 2] ![100, 300] 1
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num)
      (fun i => by fin_cases i <;> norm_num) one_pos).1
  · exact priceOf_strictMono (by norm_num) (by norm_num) one_pos one_pos
      one_pos
  · exact priceOf_lt_one (by norm_num) one_pos one_pos one_pos

/-- **NEGATIVE (PROVED).** Drop the positive income floor: at
`ι = 0` the price formula returns book value exactly and the
shortfall is zero. The lasting loss needs the positive floor; at the
boundary the claim is worth what turning it back at book value would
give. -/
theorem no_floor_NEGATIVE {β g W : ℝ} (hβ : 0 < β) (hg : 0 < g)
    (hW : 0 < W) :
    priceOf β g 0 W = 1 ∧ 1 - priceOf β g 0 W = 0 := by
  have hx : (g * β * W) ≠ 0 := (mul_pos (mul_pos hg hβ) hW).ne'
  unfold priceOf
  simp [hx]

end

end ClaimPriceDifferIrreversible

#print axioms ClaimPriceDifferIrreversible.differ_no_outside_income_book
#print axioms ClaimPriceDifferIrreversible.priceOf_strictMono
#print axioms ClaimPriceDifferIrreversible.shortfall_eq
#print axioms ClaimPriceDifferIrreversible.witness_differ
#print axioms ClaimPriceDifferIrreversible.no_floor_NEGATIVE
