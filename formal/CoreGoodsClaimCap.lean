/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods

/-!
# How far tastes can lean: the cap on `Mix`

`CoreGoods.Mix s N` asks every household to spend on each good at least the part
`s` of what that good is worth in the basket of capital. `CoreGoods.goods_loop`
finds an `s < 1` that is enough, and `CoreGoods.last_date_NEGATIVE` shows what
goes wrong at a last date when `Mix` is dropped. This file states exactly which
`s` can stand with `GoodsReg` at all.

## PROVED

- `mix_iff_cap`: under `GoodsReg`, `Mix s N` holds if and only if `s` is at most
  every household's taste for a good divided by that good's worth in the basket
  of capital, at every good that has worth in the basket. A good with no worth
  in the basket puts no cap on `s`.
- `mix_le_one`: if there is a household, `Mix s N` and `GoodsReg N` give
  `s ≤ 1`, since the tastes add up to one and the basket of capital is worth one.
- `mix_mono` and `mix_of_nonpos`: a smaller `s` always stands, and every
  `s ≤ 0` stands. So the feasible `s` are an interval running down from the cap.
- `twoG_half_sharp`: the witness `twoG (1 / 2) ![1, 1 / 2]` of `CoreGoods`
  meets `GoodsReg` and `Mix (1 / 2)`, and no larger `s` stands there, so the
  cap is met exactly and not only approached.
- `goods_witness_cap`: the `s` of `CoreGoods.goods_witness`, with unlike
  tastes, also meets the cap and `s ≤ 1`.

## NEGATIVE

- `mix_gt_one_NEGATIVE`: no `s > 1` stands with `GoodsReg` when there is a
  household.
- `taste_below_cap_NEGATIVE`: if one household's taste for one good is below
  `s` times that good's worth in the basket of capital, `Mix s N` fails.
- `twoG_above_half_NEGATIVE`: above `1 / 2`, `Mix` fails on the witness above.

## The sector claim cap that already stands

This cap is on tastes, not on claims. Claims on named sector stocks are already
capped in `CoreSectors`: `CoreSectors.LimS` asks separate claim plans to stay
nonnegative and, after a failed repair, to grow on no stock
(`b n g ≤ (1 - δ) * binS N F0 b n g`), `CoreSectors.separate_claims` shows the
pooled split `pK N g * a j n` meets those limits, gives the same consumption,
and catches up with every separate plan that meets them, and
`CoreSectors.sector_loop` carries the same statement in `SectorLoop.separate`
at the sectors' own returns. None of that caps the `s` of `Mix`; that is what
is proved here.

## Limits

- `s ≤ 1` needs a household: with no households `Mix` asks nothing and every
  `s` stands. The pointwise cap in `mix_iff_cap` needs no household.
- The cap is exact for `Mix` itself. It does not show `Mix` is needed for
  `goods_loop`; `CoreGoods` states `Mix` there as enough, not as needed, and
  `last_date_NEGATIVE` is the separate last-date failure when it is dropped.
- Tastes, baskets and prices are exactly those of `CoreGoods`; nothing here
  widens them.
-/

namespace CoreGoodsClaimCap

open Finset CoreGoods

variable {G I : Type*} [Fintype G] [DecidableEq G] {N : Goods G I} (r : GoodsReg N)

include r in
/-- What a good is worth in the basket of capital is not negative. -/
theorem cap_worth_nonneg (g : G) : 0 ≤ price N g * N.cap g :=
  mul_nonneg (price_pos r g).le (r.cap_nonneg g)

include r in
/-- **The cap on how far tastes can lean (PROVED).** Under `GoodsReg`, `Mix s N`
holds if and only if `s` is at most each household's taste for each good over
that good's worth in the basket of capital, wherever that worth is not zero. -/
theorem mix_iff_cap {s : ℝ} :
    Mix s N ↔ ∀ j g, price N g * N.cap g ≠ 0 →
      s ≤ N.θ j g / (price N g * N.cap g) := by
  constructor
  · intro h j g hne
    rw [le_div_iff₀ ((cap_worth_nonneg r g).lt_of_ne' hne)]
    exact h j g
  · intro h j g
    by_cases hne : price N g * N.cap g = 0
    · rw [hne, mul_zero]
      exact r.θ_nonneg j g
    · rw [← le_div_iff₀ ((cap_worth_nonneg r g).lt_of_ne' hne)]
      exact h j g hne

include r in
/-- **No feasible lean passes one (PROVED).** With a household present, `Mix`
and `GoodsReg` give `s ≤ 1`: the parts asked for add up to `s` times the worth
of the basket of capital, and the tastes they are asked from add up to one. -/
theorem mix_le_one [Nonempty I] {s : ℝ} (h : Mix s N) : s ≤ 1 := by
  obtain ⟨j⟩ := ‹Nonempty I›
  have hsum : ∑ g, s * (price N g * N.cap g) ≤ ∑ g, N.θ j g :=
    sum_le_sum fun g _ => h j g
  rw [← mul_sum, r.cap_one, mul_one, r.θ_sum] at hsum
  exact hsum

include r in
/-- **A smaller lean stands wherever a larger one does (PROVED).** -/
theorem mix_mono {s t : ℝ} (hts : t ≤ s) (h : Mix s N) : Mix t N :=
  fun j g => (mul_le_mul_of_nonneg_right hts (cap_worth_nonneg r g)).trans (h j g)

include r in
/-- **Every nonpositive lean stands (PROVED).** -/
theorem mix_of_nonpos {s : ℝ} (hs : s ≤ 0) : Mix s N :=
  fun j g => (mul_nonpos_of_nonpos_of_nonneg hs (cap_worth_nonneg r g)).trans
    (r.θ_nonneg j g)

include r in
/-- **NEGATIVE: a lean above one cannot stand (PROVED).** -/
theorem mix_gt_one_NEGATIVE [Nonempty I] {s : ℝ} (hs : 1 < s) : ¬ Mix s N :=
  fun h => not_lt_of_ge (mix_le_one r h) hs

/-- **NEGATIVE: a taste below the cap cannot stand (PROVED).** If one
household's taste for one good is below `s` times that good's worth in the
basket of capital, `Mix s N` fails. -/
theorem taste_below_cap_NEGATIVE {s : ℝ} {j : I} {g : G}
    (h : N.θ j g < s * (price N g * N.cap g)) : ¬ Mix s N :=
  fun hm => not_lt_of_ge (hm j g) h

/-- **Witness: the cap is met exactly (PROVED).** The two goods of `CoreGoods`
at `s = 1 / 2`, with the first household spending all it can on the second good
and the second only half of that, meet `GoodsReg` and `Mix (1 / 2)`, meet the
pointwise cap, and allow no larger lean. -/
theorem twoG_half_sharp :
    GoodsReg (twoG (1 / 2) ![1, 1 / 2]) ∧ Mix (1 / 2) (twoG (1 / 2) ![1, 1 / 2]) ∧
      (∀ j g, price (twoG (1 / 2) ![1, 1 / 2]) g * (twoG (1 / 2) ![1, 1 / 2]).cap g ≠ 0 →
        (1 / 2 : ℝ) ≤ (twoG (1 / 2) ![1, 1 / 2]).θ j g /
          (price (twoG (1 / 2) ![1, 1 / 2]) g * (twoG (1 / 2) ![1, 1 / 2]).cap g)) ∧
      ∀ s, Mix s (twoG (1 / 2) ![1, 1 / 2]) → s ≤ 1 / 2 := by
  obtain ⟨r, hm⟩ := twoG_reg (by norm_num) (by norm_num) (t := ![1, 1 / 2])
    (fun j => by fin_cases j <;> norm_num)
  refine ⟨r, hm, (mix_iff_cap r).mp hm, fun s hs => ?_⟩
  have h := hs 0 0
  rw [twoG_price] at h
  change s * (1 * 1) ≤ 1 - (1 - (1 / 2 : ℝ)) * 1 at h
  linarith

/-- **NEGATIVE: above the witness cap, `Mix` fails (PROVED).** -/
theorem twoG_above_half_NEGATIVE {s : ℝ} (hs : 1 / 2 < s) :
    ¬ Mix s (twoG (1 / 2) ![1, 1 / 2]) :=
  fun h => not_lt_of_ge (twoG_half_sharp.2.2.2 s h) hs

/-- **The witness of the complete loop meets the cap (PROVED).** The `s` found
by `CoreGoods.goods_witness`, with unlike tastes on the two goods, is at most
one and at most every pointwise cap. -/
theorem goods_witness_cap :
    ∃ s, 0 ≤ s ∧ s < 1 ∧ GoodsReg (twoG s ![1, 1 / 2]) ∧ Mix s (twoG s ![1, 1 / 2]) ∧
      s ≤ 1 ∧
      (∀ j g, price (twoG s ![1, 1 / 2]) g * (twoG s ![1, 1 / 2]).cap g ≠ 0 →
        s ≤ (twoG s ![1, 1 / 2]).θ j g /
          (price (twoG s ![1, 1 / 2]) g * (twoG s ![1, 1 / 2]).cap g)) ∧
      (twoG s ![1, 1 / 2]).θ 0 ≠ (twoG s ![1, 1 / 2]).θ 1 := by
  obtain ⟨s, -, -, -, s0, s1, -, r, hm, hne, -, -, -, -⟩ := goods_witness
  exact ⟨s, s0, s1, r, hm, mix_le_one r hm, (mix_iff_cap r).mp hm, hne⟩

end CoreGoodsClaimCap

#print axioms CoreGoodsClaimCap.cap_worth_nonneg
#print axioms CoreGoodsClaimCap.mix_iff_cap
#print axioms CoreGoodsClaimCap.mix_le_one
#print axioms CoreGoodsClaimCap.mix_mono
#print axioms CoreGoodsClaimCap.mix_of_nonpos
#print axioms CoreGoodsClaimCap.mix_gt_one_NEGATIVE
#print axioms CoreGoodsClaimCap.taste_below_cap_NEGATIVE
#print axioms CoreGoodsClaimCap.twoG_half_sharp
#print axioms CoreGoodsClaimCap.twoG_above_half_NEGATIVE
#print axioms CoreGoodsClaimCap.goods_witness_cap
