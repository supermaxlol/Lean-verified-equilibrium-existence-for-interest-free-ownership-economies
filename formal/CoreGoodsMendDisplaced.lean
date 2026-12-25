/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoodsMend

/-!
# Which named use gives way for the mending? Route A: prices and baskets

`CoreGoodsMend` left this OPEN: in `mend_goods_node` and `mend_goods_loop` the
mending is received by the sector's stock in the `CoreWear` account, but it is
not a term in `CoreGoods`' good-by-good balance, whose final use already
exhausts output. `mend_on_top_NEGATIVE` says it cannot be added on top at the
old prices, and `mend_receiver_iff` says that, at those prices, a named final
use worth exactly `mendCost` must give way.

This file takes route A of the next-piece note first: the mending is an
own-input of the sector. No named final use gives way. Gross output rises to
cover the mending term `μ g * gross g`, prices rise to cover it, and the
baskets for capital, compute, running compute and administration are rescaled
so that each is again worth one at the new prices. What gives way is the
physical size of every basket bought with one unit of value, household baskets
included: `basket` divides by the new price.

## PROVED

- `ownInputRaw`, `ownInput`, `basketWorth`: goods whose input matrix is
  `A g h + (if g = h then μ g else 0)`, with the same value added and tastes.
  `ownInputRaw` keeps the old baskets; `ownInput` rescales each basket by its
  worth at the new prices. The price is the same for both (`price_ownInput`),
  since price depends only on inputs and value added.
- `productive_ownInput`: the own-input goods are productive when some positive
  vector `x` has slack enough, `(Q.A *ᵥ x) g + μ g * x g < x g` for every `g`.
  This is the exact smallness condition route A needs; no productive lemma
  beyond the definition of `HawkinsSimon.Productive` is used or reproved.
- `ownInput_reg`: with that productivity and each old basket worth a positive
  amount at the new prices, the rescaled goods meet `GoodsReg`. The rescaling
  is exactly what restores `cap_one`, `chip_one`, `run_one` and `adm_one`.
- `ownInput_price_eq`, `ownInput_gross`: at the new prices, price covers the
  old inputs, the mending own-input `price h * μ h`, and value added
  (`CoreGoods.price_eq` reused); and gross output for any nonnegative final
  use `d`, unchanged as a vector of named uses, balances good by good with
  `μ g * gross g` named beside the old inputs, value added being the new-price
  worth of `d` (`CoreGoods.gross_ok` reused). So the receiver inside the goods
  balance is the sector's own production, and the displacement is in prices
  and basket sizes, not in a subtracted final-use vector `r`.
- `ownInput_balance`: at a `MendGoodsNode` for the rescaled goods, the node
  balance names `μ g * made g` beside the old inputs, the household baskets,
  capital, compute and administration.
- `mend_displaced_loop`: the no-last-date equilibrium of
  `CoreGoodsMend.mend_goods_loop`, specialised to the rescaled own-input
  goods, conditional on `Mix s (ownInput Q μ)` for the number `s < 1` the loop
  finds before any goods are named.
- `twoG_useW_displaced`: the yearly two-goods witness with `μ = useW`, so only
  the second sector mends, a fifth of what it makes. The new prices are
  `![17 / 15, 61 / 45]`, against `![1, 1]` before (`twoG_price`). The old
  baskets are worth `17 / 15` (capital), `61 / 45` (compute and running
  compute) and `56 / 45` (administration) at the new prices. Rescaled, capital
  is `15 / 17` of the first good instead of `1`, compute is `45 / 61` of the
  second instead of `1`, and `GoodsReg` and `Mix s` both hold for every
  `0 ≤ s < 1` and every tastes `t` in range: the capital share of spending is
  still `1` on the first good and `0` on the second, so `Mix` is not the
  blocker in this witness.
- `mend_displaced_witness`: that witness in equilibrium with no last date,
  reusing `mend_goods_loop` on the same yearly numbers as
  `mend_goods_witness`: at every node the rescaled goods balance with the
  mending named as own-input, each household has its best basket at the new
  prices, each stock rolls on with its own wear and mending, and plans and
  votes stand in baskets.

## NEGATIVE

- `twoG_useW_raw_NEGATIVE`: drop the rescaling. The own-input goods with the
  old baskets do not meet `GoodsReg`: the capital basket `![1, 0]` is worth
  `17 / 15 ≠ 1` at the new prices, so `cap_one` fails. Rescaling is not
  cosmetic; without it route A does not enter `goods_node` or the loop at all.
- `ownInput_mu_lt_one_NEGATIVE`: drop the smallness of `μ`. If some
  `1 ≤ μ h`, no `GoodsReg` for the rescaled goods can stand beside `GoodsReg`
  for the old goods: the price of `h` would have to cover at least itself
  plus positive value added. A sector cannot mend with all of what it makes.

## Limits

- **PARTIAL as a physical join, and the remaining identification is named.**
  With `μ = ν`, the goods balance names `ν g * made g` as mending, the part
  `ν g` of all the sector makes, matching `CoreWear`'s account in form. But
  `made` here is gross output of the rescaled goods, while
  `CoreGoodsMend.mendPhys` is `ν g / (1 - ν g)` times what leaves the sector
  in the `CoreSectors` account. No theorem here identifies the two gross
  outputs, so the mending term in the goods balance is not yet proved equal
  to `mendPhys`, and the stock that receives it in `WearNode` still rolls in
  `CoreSectors`' fixed parts `pK`, while `CoreGoods.part` for the rescaled
  goods moves with final use. That identification, and unlike parts with
  unlike baskets together, stay **OPEN**, as in `CoreGoods` and
  `CoreGoodsMend`.
- `Mix s (ownInput Q μ)` is proved for the two-goods witness and assumed in
  `mend_displaced_loop`. In general the rescaling changes the capital shares
  `price' g * cap' g` that `Mix` bounds, and no theorem here transfers `Mix`
  from `Q` to `ownInput Q μ` for arbitrary goods. **OPEN** in general.
- `basketWorth` positivity is assumed in `ownInput_reg` and computed in the
  witness. It is not derived from productivity alone here, because
  `CoreGoods.price_pos` itself rests on `GoodsReg`, whose basket conditions
  are what the rescaling restores.
- Routes B and C of the note are not taken here: mending paid from eating,
  which needs a new equilibrium theorem rather than a node identity, and a
  damage good delivered to the damaged stock beside `hit_goods_node`, both
  stay **OPEN**. At the old prices the answer is still
  `mend_receiver_iff`: a named use worth `mendCost` gives way. Route A
  changes the prices instead.
- The limits of `CoreWear`, `CoreHits` and `CoreGoods` stay: age wears every
  stock at one rate, a stock is mended with its own sector's good by a fixed
  part of what it makes, damage is mended at once, tastes are Cobb-Douglas,
  inputs are used in fixed amounts, and hours are fixed.
-/

namespace CoreGoodsMendDisplaced

open Finset Matrix
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreJointTuple
open CoreSectors (Net NetReg lam sα sω sγ netD net_base SectorLoop claim stock
  twoN twoN_reg twoN_pos twoN_parts twoN_lam ownD ownD_base)
open CoreGoods (Goods GoodsReg Mix GoodsNode BasketEq finalUse gross basket made part
  twoG twoG_reg twoG_price)
open CoreWear (worn mend rate WearNode wear_node wear_loop worn_reg useW useW_lt rate_eq)
open CoreHits (loss pays HitNode hit_node)
open CoreGoodsMend (mendPhys mendCost MendGoodsNode mend_goods_loop mend_receiver_iff
  mend_on_top_NEGATIVE)

variable {G : Type*} [Fintype G] [DecidableEq G] {I : Type*}

/-! ## Own-input goods, raw and rescaled -/

/-- **Goods with mending as an own-input, old baskets kept.** Making one unit
of good `h` now also uses `μ h` of good `h` itself, the part of what the
sector makes that never leaves it and mends its stock. Value added, tastes
and the four baskets are unchanged, so the baskets are in general no longer
worth one at the new prices. -/
noncomputable def ownInputRaw (Q : Goods G I) (μ : G → ℝ) : Goods G I where
  A := fun g h => Q.A g h + if g = h then μ g else 0
  b := Q.b
  θ := Q.θ
  cap := Q.cap
  chip := Q.chip
  run := Q.run
  adm := Q.adm

/-- **What an old basket is worth at the own-input prices.** -/
noncomputable def basketWorth (Q : Goods G I) (μ : G → ℝ) (v : G → ℝ) : ℝ :=
  ∑ g, CoreGoods.price (ownInputRaw Q μ) g * v g

/-- **Goods with mending as an own-input, baskets rescaled.** Same inputs,
value added and tastes as `ownInputRaw`; each basket is divided by its worth
at the new prices, so one unit of value again buys a basket worth one. The
unit of capital, compute and administration is thereby redefined: the
physical basket per unit of value is what gives way. -/
noncomputable def ownInput (Q : Goods G I) (μ : G → ℝ) : Goods G I where
  A := fun g h => Q.A g h + if g = h then μ g else 0
  b := Q.b
  θ := Q.θ
  cap := fun g => Q.cap g / basketWorth Q μ Q.cap
  chip := fun g => Q.chip g / basketWorth Q μ Q.chip
  run := fun g => Q.run g / basketWorth Q μ Q.run
  adm := fun g => Q.adm g / basketWorth Q μ Q.adm

/-- **Rescaling baskets does not move prices (PROVED).** Price depends only
on inputs and value added, which `ownInput` and `ownInputRaw` share. -/
theorem price_ownInput (Q : Goods G I) (μ : G → ℝ) :
    CoreGoods.price (ownInput Q μ) = CoreGoods.price (ownInputRaw Q μ) := rfl

/-- **The rescaled capital basket, exactly (PROVED).** -/
theorem ownInput_cap (Q : Goods G I) (μ : G → ℝ) (g : G) :
    (ownInput Q μ).cap g = Q.cap g / basketWorth Q μ Q.cap := rfl

/-- **A household basket at the new prices, exactly (PROVED).** The same
spending `e` and the same tastes buy `θ j g * e / price' g` of good `g`:
where the price has risen, the physical basket is smaller. This, with the
rescaled capital, compute and administration baskets, is the displacement. -/
theorem ownInput_basket (Q : Goods G I) (μ : G → ℝ) (j : I) (e : ℝ) (g : G) :
    basket (ownInput Q μ) j e g
      = Q.θ j g * e / CoreGoods.price (ownInput Q μ) g := rfl

/-- **The own-input row, split (PROVED).** What making the goods uses of good
`g` is the old inputs plus the mending `μ g * x g`. -/
theorem ownInput_sum (Q : Goods G I) (μ : G → ℝ) (x : G → ℝ) (g : G) :
    ∑ h, (ownInput Q μ).A g h * x h = ∑ h, Q.A g h * x h + μ g * x g := by
  show ∑ h, (Q.A g h + if g = h then μ g else 0) * x h = _
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The own-input column, split (PROVED).** What the inputs of good `h`
cost at prices `p` is the old input cost plus the mending `p h * μ h`. -/
theorem ownInput_price_sum (Q : Goods G I) (μ : G → ℝ) (p : G → ℝ) (h : G) :
    ∑ g, p g * (ownInput Q μ).A g h = ∑ g, p g * Q.A g h + p h * μ h := by
  show ∑ g, p g * (Q.A g h + if g = h then μ g else 0) = _
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **Own-input goods are productive when there is slack (PROVED).** If some
positive vector `x` is left over after the old inputs and the mending
together, `ownInput Q μ` is productive in the sense of
`HawkinsSimon.Productive`. This is the smallness of `μ` route A needs. -/
theorem productive_ownInput {Q : Goods G I} {μ : G → ℝ} (r : GoodsReg Q)
    (hμ : ∀ g, 0 ≤ μ g) {x : G → ℝ} (hx : ∀ g, 0 < x g)
    (hslack : ∀ g, (Q.A *ᵥ x) g + μ g * x g < x g) :
    HawkinsSimon.Productive (ownInput Q μ).A := by
  refine ⟨fun g h => ?_, x, hx, fun g => ?_⟩
  · show 0 ≤ Q.A g h + if g = h then μ g else 0
    have hite : 0 ≤ (if g = h then μ g else 0) := by
      split_ifs
      · exact hμ g
      · exact le_refl 0
    exact add_nonneg (r.prod.1 g h) hite
  · have h1 := hslack g
    simp only [Matrix.mulVec, Matrix.dotProduct] at h1 ⊢
    rw [ownInput_sum]
    exact h1

/-- **Rescaled own-input goods meet `GoodsReg` (PROVED).** Given productivity
of the own-input matrix and each old basket worth a positive amount at the
new prices, dividing each basket by that worth restores every basket
condition. Value added and tastes are untouched. -/
theorem ownInput_reg {Q : Goods G I} {μ : G → ℝ} (r : GoodsReg Q)
    (hprod : HawkinsSimon.Productive (ownInput Q μ).A)
    (hWcap : 0 < basketWorth Q μ Q.cap) (hWchip : 0 < basketWorth Q μ Q.chip)
    (hWrun : 0 < basketWorth Q μ Q.run) (hWadm : 0 < basketWorth Q μ Q.adm) :
    GoodsReg (ownInput Q μ) :=
  { prod := hprod
    b_pos := r.b_pos
    θ_nonneg := r.θ_nonneg
    θ_sum := r.θ_sum
    cap_nonneg := fun g => div_nonneg (r.cap_nonneg g) hWcap.le
    cap_one := by
      show ∑ g, CoreGoods.price (ownInput Q μ) g * (Q.cap g / basketWorth Q μ Q.cap) = 1
      rw [price_ownInput]
      unfold basketWorth
      simp only [mul_div_assoc, ← Finset.sum_div]
      exact div_self (ne_of_gt hWcap)
    chip_nonneg := fun g => div_nonneg (r.chip_nonneg g) hWchip.le
    chip_one := by
      show ∑ g, CoreGoods.price (ownInput Q μ) g * (Q.chip g / basketWorth Q μ Q.chip) = 1
      rw [price_ownInput]
      unfold basketWorth
      simp only [mul_div_assoc, ← Finset.sum_div]
      exact div_self (ne_of_gt hWchip)
    run_nonneg := fun g => div_nonneg (r.run_nonneg g) hWrun.le
    run_one := by
      show ∑ g, CoreGoods.price (ownInput Q μ) g * (Q.run g / basketWorth Q μ Q.run) = 1
      rw [price_ownInput]
      unfold basketWorth
      simp only [mul_div_assoc, ← Finset.sum_div]
      exact div_self (ne_of_gt hWrun)
    adm_nonneg := fun g => div_nonneg (r.adm_nonneg g) hWadm.le
    adm_one := by
      show ∑ g, CoreGoods.price (ownInput Q μ) g * (Q.adm g / basketWorth Q μ Q.adm) = 1
      rw [price_ownInput]
      unfold basketWorth
      simp only [mul_div_assoc, ← Finset.sum_div]
      exact div_self (ne_of_gt hWadm) }

/-- **The new price covers the mending (PROVED).** `CoreGoods.price_eq` for
the rescaled goods, with the own-input column split: price is old input cost,
plus `price h * μ h` for the mending, plus value added. -/
theorem ownInput_price_eq {Q : Goods G I} {μ : G → ℝ} (rq' : GoodsReg (ownInput Q μ))
    (h : G) :
    CoreGoods.price (ownInput Q μ) h
      = (∑ g, CoreGoods.price (ownInput Q μ) g * Q.A g h
          + CoreGoods.price (ownInput Q μ) h * μ h) + Q.b h := by
  have h1 := CoreGoods.price_eq rq' h
  rw [ownInput_price_sum] at h1
  exact h1

/-- **Gross output covers the mending, final use unchanged (PROVED).**
`CoreGoods.gross_ok` for the rescaled goods: for any nonnegative final use
`d` — the same named uses, no vector subtracted — gross output balances good
by good with `μ g * gross g` named beside the old inputs, and value added is
the worth of `d` at the new prices. -/
theorem ownInput_gross {Q : Goods G I} {μ : G → ℝ} (rq' : GoodsReg (ownInput Q μ))
    {d : G → ℝ} (hd : ∀ g, 0 ≤ d g) :
    (∀ g, 0 ≤ gross (ownInput Q μ) d g)
      ∧ (∀ g, gross (ownInput Q μ) d g
          = (∑ h, Q.A g h * gross (ownInput Q μ) d h
              + μ g * gross (ownInput Q μ) d g) + d g)
      ∧ ∑ h, Q.b h * gross (ownInput Q μ) d h
          = ∑ g, CoreGoods.price (ownInput Q μ) g * d g := by
  obtain ⟨h1, h2, h3⟩ := CoreGoods.gross_ok rq' hd
  refine ⟨h1, fun g => ?_, h3⟩
  rw [h2 g, ownInput_sum (x := fun h => gross (ownInput Q μ) d h)]

/-- **NEGATIVE: a sector cannot mend with all it makes (PROVED).** Drop the
smallness of `μ` at some sector `h`, `1 ≤ μ h`. Then the rescaled goods
cannot meet `GoodsReg` beside the old goods: by `ownInput_price_eq` the
price of `h` covers at least itself, the nonnegative old input cost, and
positive value added. -/
theorem ownInput_mu_lt_one_NEGATIVE {Q : Goods G I} {μ : G → ℝ} (r : GoodsReg Q)
    (rq' : GoodsReg (ownInput Q μ)) (h : G) : μ h < 1 := by
  by_contra hge
  push_neg at hge
  have hprice := ownInput_price_eq rq' h
  have hsum : 0 ≤ ∑ g, CoreGoods.price (ownInput Q μ) g * Q.A g h :=
    Finset.sum_nonneg fun g _ =>
      mul_nonneg (CoreGoods.price_pos rq' g).le (r.prod.1 g h)
  have hp := CoreGoods.price_pos rq' h
  have hμp : CoreGoods.price (ownInput Q μ) h
      ≤ CoreGoods.price (ownInput Q μ) h * μ h := by
    nth_rewrite 1 [← mul_one (CoreGoods.price (ownInput Q μ) h)]
    exact mul_le_mul_of_nonneg_left hge hp.le
  have hb := r.b_pos h
  linarith

/-! ## The two-goods witness: exact prices, exact rescaling, exact failure -/

/-- **The yearly goods with the second sector mending are productive
(PROVED)**, with the all-ones vector as slack witness: row sums of the
own-input matrix are `3 / 10` and `7 / 10`. -/
theorem productive_twoG_useW (s : ℝ) (t : Fin 2 → ℝ) :
    HawkinsSimon.Productive (ownInputRaw (twoG s t) useW).A :=
  ⟨fun g h => by fin_cases g <;> fin_cases h <;> norm_num [ownInputRaw, twoG, useW],
    fun _ => 1, fun _ => one_pos,
    fun g => by
      fin_cases g <;>
        norm_num [ownInputRaw, twoG, useW, Matrix.mulVec, Matrix.dotProduct,
          Fin.sum_univ_two]⟩

/-- **The new prices in the witness, exactly (PROVED).** Mending a fifth of
what the second sector makes moves prices from `![1, 1]` to
`![17 / 15, 61 / 45]`. Proved as `twoG_price` is, by injectivity of
`1 - Aᵀ` from `HawkinsSimon.productive_transpose`. -/
theorem price_raw_twoG_useW (s : ℝ) (t : Fin 2 → ℝ) :
    CoreGoods.price (ownInputRaw (twoG s t) useW) = ![17 / 15, 61 / 45] := by
  have hp := HawkinsSimon.productive_transpose (productive_twoG_useW s t)
  refine Matrix.mulVec_injective_iff_isUnit.mpr (HawkinsSimon.isUnit_one_sub hp) ?_
  show (1 - (ownInputRaw (twoG s t) useW).Aᵀ)
      *ᵥ ((1 - (ownInputRaw (twoG s t) useW).Aᵀ)⁻¹
        *ᵥ (ownInputRaw (twoG s t) useW).b)
    = (1 - (ownInputRaw (twoG s t) useW).Aᵀ) *ᵥ ![17 / 15, 61 / 45]
  rw [HawkinsSimon.one_sub_mulVec_inv hp, Matrix.sub_mulVec, Matrix.one_mulVec]
  funext g
  fin_cases g <;>
    norm_num [ownInputRaw, twoG, useW, Matrix.mulVec, Matrix.dotProduct,
      Fin.sum_univ_two, Matrix.transpose_apply]

/-- **NEGATIVE: without rescaling, route A does not enter (PROVED).** The
own-input yearly goods with the old baskets fail `GoodsReg`: the capital
basket `![1, 0]` is worth `17 / 15 ≠ 1` at the new prices, so `cap_one`
fails. This is the exact counterexample the note asked for first. -/
theorem twoG_useW_raw_NEGATIVE (s : ℝ) (t : Fin 2 → ℝ) :
    ¬ GoodsReg (ownInputRaw (twoG s t) useW) := by
  intro hr
  have hc := hr.cap_one
  rw [price_raw_twoG_useW] at hc
  norm_num [ownInputRaw, twoG, Fin.sum_univ_two] at hc

/-- **What the old capital basket is worth at the new prices (PROVED).** -/
theorem basketWorth_twoG_useW_cap (s : ℝ) (t : Fin 2 → ℝ) :
    basketWorth (twoG s t) useW (twoG s t).cap = 17 / 15 := by
  unfold basketWorth
  rw [price_raw_twoG_useW]
  norm_num [twoG, Fin.sum_univ_two]

/-- **What the old compute basket is worth at the new prices (PROVED).** -/
theorem basketWorth_twoG_useW_chip (s : ℝ) (t : Fin 2 → ℝ) :
    basketWorth (twoG s t) useW (twoG s t).chip = 61 / 45 := by
  unfold basketWorth
  rw [price_raw_twoG_useW]
  norm_num [twoG, Fin.sum_univ_two]

/-- **What the old running-compute basket is worth at the new prices
(PROVED).** -/
theorem basketWorth_twoG_useW_run (s : ℝ) (t : Fin 2 → ℝ) :
    basketWorth (twoG s t) useW (twoG s t).run = 61 / 45 := by
  unfold basketWorth
  rw [price_raw_twoG_useW]
  norm_num [twoG, Fin.sum_univ_two]

/-- **What the old administration basket is worth at the new prices
(PROVED).** -/
theorem basketWorth_twoG_useW_adm (s : ℝ) (t : Fin 2 → ℝ) :
    basketWorth (twoG s t) useW (twoG s t).adm = 56 / 45 := by
  unfold basketWorth
  rw [price_raw_twoG_useW]
  norm_num [twoG, Fin.sum_univ_two]

/-- **The rescaled witness goods stand, and `Mix` with them (PROVED).** For
every `0 ≤ s < 1` and tastes `t` in range, the rescaled own-input yearly
goods meet `GoodsReg` and `Mix s`, at prices `![17 / 15, 61 / 45]`, with
capital `15 / 17` of the first good and compute `45 / 61` of the second,
where both were `1`. The unrescaled goods fail `GoodsReg`
(`twoG_useW_raw_NEGATIVE`). `Mix` survives because the capital share of
spending is still `1` on the first good and `0` on the second. -/
theorem twoG_useW_displaced {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) {t : Fin 2 → ℝ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    GoodsReg (ownInput (twoG s t) useW) ∧ Mix s (ownInput (twoG s t) useW)
      ∧ CoreGoods.price (ownInput (twoG s t) useW) = ![17 / 15, 61 / 45]
      ∧ ¬ GoodsReg (ownInputRaw (twoG s t) useW)
      ∧ (ownInput (twoG s t) useW).cap 0 = 15 / 17
      ∧ (ownInput (twoG s t) useW).chip 1 = 45 / 61 := by
  obtain ⟨rq, hmix⟩ := twoG_reg h0 h1 ht
  have hWcap := basketWorth_twoG_useW_cap s t
  have hWchip := basketWorth_twoG_useW_chip s t
  have hWrun := basketWorth_twoG_useW_run s t
  have hWadm := basketWorth_twoG_useW_adm s t
  have rq' : GoodsReg (ownInput (twoG s t) useW) :=
    ownInput_reg rq (productive_twoG_useW s t)
      (by rw [hWcap]; norm_num) (by rw [hWchip]; norm_num)
      (by rw [hWrun]; norm_num) (by rw [hWadm]; norm_num)
  have e0 : CoreGoods.price (ownInput (twoG s t) useW) 0
      * (ownInput (twoG s t) useW).cap 0 = 1 := by
    rw [price_ownInput, price_raw_twoG_useW]
    show ![17 / 15, 61 / 45] 0 * ((twoG s t).cap 0 / basketWorth (twoG s t) useW (twoG s t).cap)
      = 1
    rw [hWcap]
    norm_num [twoG]
  have e1 : CoreGoods.price (ownInput (twoG s t) useW) 1
      * (ownInput (twoG s t) useW).cap 1 = 0 := by
    rw [price_ownInput, price_raw_twoG_useW]
    show ![17 / 15, 61 / 45] 1 * ((twoG s t).cap 1 / basketWorth (twoG s t) useW (twoG s t).cap)
      = 0
    rw [hWcap]
    norm_num [twoG]
  refine ⟨rq', fun j g => ?_, by rw [price_ownInput, price_raw_twoG_useW],
    twoG_useW_raw_NEGATIVE s t, ?_, ?_⟩
  · fin_cases g
    · rw [e0, mul_one]
      have h0' := hmix j 0
      rw [twoG_price] at h0'
      simpa [ownInput, twoG] using h0'
    · rw [e1, mul_zero]
      exact rq.θ_nonneg j 1
  · show (twoG s t).cap 0 / basketWorth (twoG s t) useW (twoG s t).cap = 15 / 17
    rw [hWcap]
    norm_num [twoG]
  · show (twoG s t).chip 1 / basketWorth (twoG s t) useW (twoG s t).chip = 45 / 61
    rw [hWchip]
    norm_num [twoG]

/-! ## The node balance and the equilibrium -/

section Node

variable {Nd κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The mending named in the node balance (PROVED).** At a node carrying
the rescaled own-input goods and the mended stocks, good `g` is used up by
the old inputs, by the mending `μ g * made g` received by its own sector's
production, by the household baskets at the new prices, and by capital,
compute and administration in their rescaled baskets. No named final use is
subtracted; the baskets are smaller. -/
theorem ownInput_balance {Q : Goods G I} {μ : G → ℝ} {N : Net G} {ν : G → ℝ}
    {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ} {n : Nd}
    (h : MendGoodsNode (ownInput Q μ) N ν V z a n) (g : G) :
    made (ownInput Q μ) V z a n g
        + (ownInput Q μ).cap g * ((1 - V.P.δ) * kN V plain z n)
      = (∑ h, Q.A g h * made (ownInput Q μ) V z a n h
          + μ g * made (ownInput Q μ) V z a n g)
        + ∑ j, basket (ownInput Q μ) j (eats V z a j n) g
        + (ownInput Q μ).cap g * z n 0
        + (ownInput Q μ).chip g * iN V plain z n
        + (ownInput Q μ).run g * (V.prod.uc * used V z n)
        + (ownInput Q μ).adm g * (V.lam n * yN V plain z n) := by
  have hg := h.goods.goods g
  rwa [ownInput_sum (x := fun h => made (ownInput Q μ) V z a n h)] at hg

end Node

section Loop

universe u

variable {S : Type u} {κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Fintype S]

/-- **Mending as own-input in equilibrium with no last date, conditional on
`Mix` at the new prices (PROVED).** `CoreGoodsMend.mend_goods_loop`
specialised to the rescaled own-input goods: there is an equilibrium with no
last date and a number `s < 1`, found before any goods are named, such that
if tastes lean enough to the rescaled capital basket, `Mix s (ownInput Q μ)`,
then at every node the goods balance with the mending named as own-input
(`ownInput_balance`), each household has its best basket at the new prices,
each stock rolls on less its own wear plus its mending and its new capital,
and plans and votes stand in baskets. Whether `Mix` transfers from `Q` in
general is OPEN; in the two-goods witness it holds
(`twoG_useW_displaced`). -/
theorem mend_displaced_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I]
    {N : Net G} (r : NetReg N) (hl : ∀ g, 0 < lam N g) {ν : G → ℝ}
    (hν0 : ∀ g, 0 ≤ ν g) (hν : ∀ g, ν g < 1) {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ}
    {u lbar : ℝ} {k : ℕ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k)
    (Q : Goods G I) (μ : G → ℝ) (rq' : GoodsReg (ownInput Q μ)) :
    ∃ (s m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ),
      0 ≤ s ∧ s < 1 ∧ 0 < m0 ∧ 0 < cT ∧
      SectorLoop (worn N ν) e x0 f P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      (Mix s (ownInput Q μ) →
        (∀ n, MendGoodsNode (ownInput Q μ) N ν
          (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n) ∧
        BasketEq (ownInput Q μ) (onTree e x0 f P (netD (worn N ν) D) u) cT z a) := by
  obtain ⟨s, m0, M, cT, ch, z, a, hs0, hs1, hm0, hcT, hloop, hband, hcap, hgoods⟩ :=
    mend_goods_loop r hl hν0 hν b hc hw hj hu hx0 hP hP1 hlev hrow
  refine ⟨s, m0, M, cT, ch, z, a, hs0, hs1, hm0, hcT, hloop, hband, hcap, fun hmix => ?_⟩
  exact hgoods (ownInput Q μ) rq' hmix

end Loop

/-! ## Witness in equilibrium -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- **Witness (PROVED).** The yearly economy with two sectors and two goods,
only the second stock worn by use and mended with a fifth of what it makes,
now with the mending inside the goods balance as an own-input. Prices are
`![17 / 15, 61 / 45]`, capital is `15 / 17` of the first good and compute
`45 / 61` of the second per unit of value, the unrescaled goods fail
`GoodsReg`, and at every node of an equilibrium with no last date the
rescaled goods balance with the mending named (`ownInput_balance`), baskets
are best at the new prices, each stock rolls on with its own wear and
mending, and plans and votes stand in baskets. Which use gave way: none of
the named final uses; the physical baskets per unit of value did. -/
theorem mend_displaced_witness :
    ∃ (s cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      let V := voteOn (itree Bool) ihl shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
        fun _ => cT
      0 ≤ s ∧ s < 1 ∧
      SectorLoop (worn twoN useW) shock canonicalInstitutionalState
        (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) cT z a ∧
      GoodsReg (ownInput (twoG s ![1, 1 / 2]) useW)
        ∧ Mix s (ownInput (twoG s ![1, 1 / 2]) useW) ∧
      CoreGoods.price (ownInput (twoG s ![1, 1 / 2]) useW) = ![17 / 15, 61 / 45] ∧
      ¬ GoodsReg (ownInputRaw (twoG s ![1, 1 / 2]) useW) ∧
      (ownInput (twoG s ![1, 1 / 2]) useW).cap 0 = 15 / 17 ∧
      (ownInput (twoG s ![1, 1 / 2]) useW).chip 1 = 45 / 61 ∧
      (∀ n, MendGoodsNode (ownInput (twoG s ![1, 1 / 2]) useW) twoN useW V z a n) ∧
      BasketEq (ownInput (twoG s ![1, 1 / 2]) useW)
        (onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
          (netD (worn twoN useW) ownD) (1 / 10000)) cT z a := by
  obtain ⟨h1, h2, -⟩ := twoN_parts
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨s, m0, M, cT, ch, z, a, hs0, hs1, -, -, hloop, -, -, hgoods⟩ :=
    mend_goods_loop (S := Bool) (e := shock) (x0 := canonicalInstitutionalState) (P := cutP)
      (u := 1 / 10000) (f := tightRule canonicalInstitutionalState) (k := 1) twoN_reg twoN_pos
      (fun g => by fin_cases g <;> norm_num [useW]) useW_lt ownD_base
      (by rw [h1]; norm_num [ownD, yearD]) (by rw [h2]; norm_num [ownD, yearD])
      (fun j => Or.inl (by show (0 : ℝ) < 1 / 2; norm_num)) (by norm_num) hv hP
      (fun _ => by norm_num [cutP])
      (fun n => by
        have h1 : levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
            (ihl n) ≤ 200 := by
          show (if _ then 2 * 100 else 100) ≤ 200
          split_ifs <;> norm_num
        have h2 : (levyAt shock canonicalInstitutionalState (tightRule canonicalInstitutionalState)
            (ihl n) : ℝ) ≤ 200 := by exact_mod_cast h1
        linarith)
      (raise_row_inf hP hv fun h s _ hc => ((tight_stock hv canonical_tight.1
        (fun s => by cases s <;> decide) h).2.2.2 s).2 hc)
  obtain ⟨rq', hmix', hprice', hrawneg, hcap', hchip'⟩ :=
    twoG_useW_displaced hs0 hs1 (t := ![1, 1 / 2])
      (fun j => by fin_cases j <;> norm_num)
  obtain ⟨hmend, hbasket⟩ := hgoods (ownInput (twoG s ![1, 1 / 2]) useW) rq' hmix'
  exact ⟨s, cT, z, a, hs0, hs1, hloop, rq', hmix', hprice', hrawneg, hcap', hchip',
    hmend, hbasket⟩

end Witness

end CoreGoodsMendDisplaced

#print axioms CoreGoodsMendDisplaced.price_ownInput
#print axioms CoreGoodsMendDisplaced.ownInput_cap
#print axioms CoreGoodsMendDisplaced.ownInput_basket
#print axioms CoreGoodsMendDisplaced.ownInput_sum
#print axioms CoreGoodsMendDisplaced.ownInput_price_sum
#print axioms CoreGoodsMendDisplaced.productive_ownInput
#print axioms CoreGoodsMendDisplaced.ownInput_reg
#print axioms CoreGoodsMendDisplaced.ownInput_price_eq
#print axioms CoreGoodsMendDisplaced.ownInput_gross
#print axioms CoreGoodsMendDisplaced.ownInput_mu_lt_one_NEGATIVE
#print axioms CoreGoodsMendDisplaced.productive_twoG_useW
#print axioms CoreGoodsMendDisplaced.price_raw_twoG_useW
#print axioms CoreGoodsMendDisplaced.twoG_useW_raw_NEGATIVE
#print axioms CoreGoodsMendDisplaced.basketWorth_twoG_useW_cap
#print axioms CoreGoodsMendDisplaced.basketWorth_twoG_useW_chip
#print axioms CoreGoodsMendDisplaced.basketWorth_twoG_useW_run
#print axioms CoreGoodsMendDisplaced.basketWorth_twoG_useW_adm
#print axioms CoreGoodsMendDisplaced.twoG_useW_displaced
#print axioms CoreGoodsMendDisplaced.ownInput_balance
#print axioms CoreGoodsMendDisplaced.mend_displaced_loop
#print axioms CoreGoodsMendDisplaced.mend_displaced_witness
