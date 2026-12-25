/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods

/-!
# A sector's part moves with final use: no fixed stock split in many goods

`CoreGoods.part` is a sector's part of value added at a node,
`N.b h * made … h / yN …`, and `CoreGoodsMend` records the limit beside
`CoreSectors.pK`: in `CoreSectors` capital is split between sectors by the
fixed parts `pK`, while in `CoreGoods` a sector's part moves with final use,
and no theorem makes the two parts one. This file states that movement
exactly, at the level of final use, reusing `CoreGoods.gross_ok` by name and
reproving nothing about the goods balance.

## PROVED

- `partOf`: the part of value added sector `h` adds when final use is `d`,
  `N.b h * gross N d h / ∑ g, price N g * d g`. At a node this is
  `CoreGoods.part` with `made` unfolded and output written as the worth of
  final use (`CoreGoods.gross_ok`).
- `partOf_sum`: under `GoodsReg` and nonnegative final use of positive
  worth, the parts add up to one. This is `gross_ok`'s value-added identity
  divided by the worth of final use.
- `partOf_nonneg`: each part is nonnegative there, from `gross_ok` and
  `GoodsReg.b_pos`.
- `partOf_scale`: scaling final use by a positive factor does not move any
  part. Growth of final use in fixed proportions keeps the parts still;
  that is the one-final-good shape, stated here as the exact invariance.
- `twoG_partOf_moves`: in the witness `twoG (1 / 2) ![1, 1 / 2]`, final use
  `![1, 0]` and final use `![0, 1]`, each of worth one at the determined
  prices (`CoreGoods.twoG_price`), give sector `0` unlike parts. The values
  are computed from `gross_ok`'s balance equations, not from a new inverse.

## NEGATIVE

- `fixed_part_NEGATIVE`: there is no fixed split `p : Fin 2 → ℝ` that is
  sector `0`'s part at both final uses above. A stock account
  `stock h = p h * K` with `p` fixed therefore does not roll with the
  many-goods part when final use changes its proportions: either final use
  stays in fixed proportions (`partOf_scale`), or the stock split itself
  must move, or the two accountings stay side by side as in
  `CoreGoodsMend`. Which one the loop carries is OPEN.
- `partOf_zero_worth_NEGATIVE`: at final use of worth zero the parts are
  all zero by the definition's division, so they do not add up to one;
  positive worth in `partOf_sum` cannot be dropped.

## Limits (PARTIAL / OPEN)

- This is final-use algebra beside the node, not a stock roll inside
  `GoodsNode` / `BasketEq`: no theorem here derives the next node's sector
  stocks from this node's parts, mending and new capital together, and
  none identifies `partOf` with `CoreSectors.pK` / `pC`. That join, with
  unlike parts and unlike baskets, remains OPEN as in `CoreGoods`,
  `CoreGoodsMend` and `CoreGoodsUnlikeJoin`.
- The movement is shown for the two-goods witness. A general condition on
  `A` and `b` for when every sector's part is still under every final use
  (the like-parts shape) is not stated here; `CoreGoodsLikeParts` states
  the price side of that condition.

Reuse audit: `CoreGoods.gross_ok`, `CoreGoods.twoG`, `CoreGoods.twoG_price`,
`CoreGoods.twoG_reg`, `CoreGoods.GoodsReg`, `CoreGoods.price`,
`CoreGoods.gross`. Nothing else is applied.
-/

namespace CoreGoodsPartMoves

open Finset
open CoreGoods (Goods GoodsReg price gross twoG)

variable {G I : Type*} [Fintype G] {N : Goods G I}

/-- **A sector's part of value added at a final use.** -/
noncomputable def partOf (N : Goods G I) (d : G → ℝ) (h : G) : ℝ :=
  N.b h * gross N d h / ∑ g, price N g * d g

/-- **The parts add up to one (PROVED)**, by `CoreGoods.gross_ok`. -/
theorem partOf_sum (r : GoodsReg N) {d : G → ℝ} (hd : ∀ g, 0 ≤ d g)
    (hY : 0 < ∑ g, price N g * d g) : ∑ h, partOf N d h = 1 := by
  have h := (CoreGoods.gross_ok r hd).2.2
  unfold partOf
  rw [← sum_div, h]
  exact div_self hY.ne'

/-- **Each part is nonnegative (PROVED)**, by `CoreGoods.gross_ok`. -/
theorem partOf_nonneg (r : GoodsReg N) {d : G → ℝ} (hd : ∀ g, 0 ≤ d g)
    (hY : 0 < ∑ g, price N g * d g) (h : G) : 0 ≤ partOf N d h := by
  unfold partOf
  exact div_nonneg (mul_nonneg (r.b_pos h).le ((CoreGoods.gross_ok r hd).1 h)) hY.le

/-- **Fixed proportions keep the parts still (PROVED).** Scaling final use
by a positive factor scales gross output and worth alike. -/
theorem partOf_scale (N : Goods G I) {t : ℝ} (ht : t ≠ 0) (d : G → ℝ) (h : G) :
    partOf N (fun g => t * d g) h = partOf N d h := by
  have hg : gross N (fun g => t * d g) = fun g => t * gross N d g := by
    unfold gross
    rw [show (fun g => t * d g) = t • d from rfl, Matrix.mulVec_smul]
    rfl
  unfold partOf
  rw [hg]
  simp only [mul_sum]
  rw [show (∑ g, price N g * (t * d g)) = t * ∑ g, price N g * d g from
    (mul_sum ..).symm.trans (sum_congr rfl fun g _ => by ring)]
  field_simp
  ring

/-- The two-goods witness meets `GoodsReg`, by `CoreGoods.twoG_reg`. -/
theorem twoG_reg' : GoodsReg (twoG (1 / 2) ![1, 1 / 2]) :=
  (CoreGoods.twoG_reg (by norm_num) (by norm_num) (fun j => by
    fin_cases j <;> norm_num)).1

/-- Gross output of the witness at final use `![1, 0]`, from the balance
equations of `CoreGoods.gross_ok`. -/
theorem twoG_gross_fst :
    gross (twoG (1 / 2) ![1, 1 / 2]) ![1, 0] 0 = 80 / 61 ∧
      gross (twoG (1 / 2) ![1, 1 / 2]) ![1, 0] 1 = 30 / 61 := by
  have h := (CoreGoods.gross_ok twoG_reg' (d := ![1, 0]) (fun g => by
    fin_cases g <;> norm_num)).2.1
  have h0 := h 0
  have h1 := h 1
  simp only [twoG, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  constructor <;> linarith

/-- Gross output of the witness at final use `![0, 1]`, likewise. -/
theorem twoG_gross_snd :
    gross (twoG (1 / 2) ![1, 1 / 2]) ![0, 1] 0 = 10 / 61 ∧
      gross (twoG (1 / 2) ![1, 1 / 2]) ![0, 1] 1 = 80 / 61 := by
  have h := (CoreGoods.gross_ok twoG_reg' (d := ![0, 1]) (fun g => by
    fin_cases g <;> norm_num)).2.1
  have h0 := h 0
  have h1 := h 1
  simp only [twoG, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] at h0 h1
  constructor <;> linarith

/-- **Sector `0`'s part moves between the two final uses (PROVED).** Each
final use is worth one at the determined prices, by `CoreGoods.twoG_price`. -/
theorem twoG_partOf_moves :
    partOf (twoG (1 / 2) ![1, 1 / 2]) ![1, 0] 0 = 40 / 61 ∧
      partOf (twoG (1 / 2) ![1, 1 / 2]) ![0, 1] 0 = 5 / 61 := by
  have hp := CoreGoods.twoG_price (1 / 2) ![1, 1 / 2]
  unfold partOf
  rw [twoG_gross_fst.1, twoG_gross_snd.1]
  simp [hp, twoG, Fin.sum_univ_two]
  norm_num

/-- **No fixed split is sector `0`'s part at both final uses (NEGATIVE).**
A fixed stock split does not roll with the many-goods part when final use
changes its proportions. -/
theorem fixed_part_NEGATIVE :
    ¬ ∃ p : Fin 2 → ℝ,
      p 0 = partOf (twoG (1 / 2) ![1, 1 / 2]) ![1, 0] 0 ∧
        p 0 = partOf (twoG (1 / 2) ![1, 1 / 2]) ![0, 1] 0 := by
  rintro ⟨p, h1, h2⟩
  rw [twoG_partOf_moves.1] at h1
  rw [twoG_partOf_moves.2] at h2
  norm_num at h1 h2
  linarith

/-- **Positive worth cannot be dropped (NEGATIVE).** At final use zero the
parts do not add up to one. -/
theorem partOf_zero_worth_NEGATIVE :
    ∑ h, partOf (twoG (1 / 2) ![1, 1 / 2]) (fun _ => 0) h ≠ 1 := by
  simp [partOf]

#print axioms CoreGoodsPartMoves.partOf_sum
#print axioms CoreGoodsPartMoves.partOf_scale
#print axioms CoreGoodsPartMoves.twoG_partOf_moves
#print axioms CoreGoodsPartMoves.fixed_part_NEGATIVE
#print axioms CoreGoodsPartMoves.partOf_zero_worth_NEGATIVE

end CoreGoodsPartMoves
