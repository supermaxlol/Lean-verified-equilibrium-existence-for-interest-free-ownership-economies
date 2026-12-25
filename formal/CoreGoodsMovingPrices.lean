/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods

/-!
# Moving prices: what one fixed list of prices cannot do, and baskets at a node's prices

`CoreGoods.goods_loop` has one list of prices, `CoreGoods.price N`, the same at every
node: its sectors all add value with the same parts of capital, labour and compute, so
`CoreGoods.price_eq` fixes the prices once and for all. `CoreSectors.sector_loop` has
sectors with unlike parts and named stocks, and `CoreSectors.price_moves` shows their
prices move with capital. This file is the narrow join between the two, and it is
mostly a counterexample plus the basket algebra at a price list that may depend on
the node.

## PROVED

- `basketAt_ok`, `basketAt_best`: at ANY positive price list `p` (in particular a
  node's own `p n`), Cobb-Douglas tastes `θ` buy the basket `θ g * e / p g` for
  spending `e`, it costs exactly `e`, its composite is `worthAt p θ * e`, and no
  basket costing at most `e` has a larger composite. This is `CoreGoods.basket_best`
  with `CoreGoods.price N` replaced by an arbitrary `p`; the proof is the same
  generalisation of its `CoreSectors.cd_costs` argument, and
  `basket_best_at_fixed` recovers the fixed-price statement from it.
- `expenditure_lower`, `expenditure_attained`: reaching composite `u ≥ 0` at prices
  `p` costs at least `u / worthAt p θ`, and the basket above attains that bound, so
  `u / worthAt p θ` is the exact least expenditure. At a node, `worthAt (p n) θ`
  moves with `p n`, so the spending that buys a given composite moves too
  (`node_basket_best`, `node_expenditure_lower`).
- `worthAt_sectorPrice_lt`: in the two sectors of `CoreSectors.twoN`, with tastes
  `![1/2, 1/2]`, one unit of spending is worth strictly more at capital `K = 2` than
  at `K = 1` (labour and compute `1`): the capital-heavy good is cheaper.

## NEGATIVE

- `fixed_price_NEGATIVE`, `scaled_fixed_price_NEGATIVE`: no single list of prices
  `q`, even rescaled node by node by scalars `c` and `d`, equals the sector prices
  at both `K = 1` and `K = 2`. Rescaling cannot save it because good `0`'s sector
  price is `1` at every capital (`sectorPrice_zero`), so the relative price itself
  moves (`sectorPrice_one_lt`, which is `CoreSectors.price_moves` at `K = 1, 2`).
- `goods_price_NEGATIVE`, `goods_price_scaled_NEGATIVE`,
  `goods_price_node_NEGATIVE`: in particular `CoreGoods.price N`, for any goods
  `N`, is not the sector price list at both capitals, with or without a node scalar.
  So `goods_loop`'s one price list cannot be identified with the prices of
  `sector_loop`'s unlike sectors across nodes where capital differs.

## OPEN

- The full equilibrium join is OPEN. Nothing here puts node prices `p n` inside
  `CoreGoods.GoodsNode` or `BasketEq`, makes the core's one utility equal a
  composite whose worth `worthAt (p n) θ` varies by node, redoes `Mix` and the
  worth-one baskets (`cap`, `chip`, `run`, `adm`) at moving prices, or joins named
  sector stocks to unlike household baskets in one loop. The counterexample shows
  the fixed-price route to that join cannot work; the basket and expenditure
  formulas above are the node-price pieces such a join would have to use.
-/

namespace CoreGoodsMovingPrices

open Finset

variable {G I : Type*} [Fintype G] [DecidableEq G]

/-! ## Baskets at any price list -/

/-- What one unit of spending is worth at prices `p` for tastes `θ`. At
`p = CoreGoods.price N` and `θ = N.θ j` this is `CoreGoods.worth N j`
(`worthAt_price`). -/
noncomputable def worthAt (p θ : G → ℝ) : ℝ := ∏ g, (θ g / p g) ^ θ g

/-- The basket that `e` units of spending buy at prices `p` for tastes `θ`. -/
noncomputable def basketAt (p θ : G → ℝ) (e : ℝ) (g : G) : ℝ := θ g * e / p g

section Basket

variable {p θ : G → ℝ} (hp : ∀ g, 0 < p g) (hθ : ∀ g, 0 ≤ θ g) (hθ1 : ∑ g, θ g = 1)
include hp hθ

theorem worthAt_pos : 0 < worthAt p θ := prod_pos fun g _ => by
  rcases (hθ g).eq_or_lt with h | h
  · rw [← h, Real.rpow_zero]; exact one_pos
  · exact Real.rpow_pos_of_pos (div_pos h (hp g)) _

include hθ1 in
/-- **The basket at prices `p` costs what is spent and is worth `worthAt p θ`
times it (PROVED).** The `basket_ok` of `CoreGoods`, at any price list. -/
theorem basketAt_ok {e : ℝ} (he : 0 ≤ e) : (∀ g, 0 ≤ basketAt p θ e g) ∧
    ∑ g, p g * basketAt p θ e g = e ∧ CoreGoods.comp θ (basketAt p θ e) = worthAt p θ * e := by
  refine ⟨fun g => div_nonneg (mul_nonneg (hθ g) he) (hp g).le, ?_, ?_⟩
  · have h : ∀ g, p g * basketAt p θ e g = θ g * e := fun g => by
      unfold basketAt; have := (hp g).ne'; field_simp
    simp only [h]; rw [← sum_mul, hθ1, one_mul]
  · unfold CoreGoods.comp worthAt basketAt
    have h : ∀ g, (θ g * e / p g) ^ θ g = (θ g / p g) ^ θ g * e ^ θ g := fun g => by
      rw [show θ g * e / p g = θ g / p g * e by ring,
        Real.mul_rpow (div_nonneg (hθ g) (hp g).le) he]
    simp only [h]
    rw [prod_mul_distrib]
    congr 1
    rcases he.eq_or_lt with h0 | h0
    · subst h0
      obtain ⟨g, hg⟩ : ∃ g, θ g ≠ 0 := by
        by_contra hn
        push Not at hn
        have hsum : ∑ g, θ g = 0 := sum_eq_zero fun g _ => hn g
        rw [hsum] at hθ1
        exact one_ne_zero hθ1.symm
      exact prod_eq_zero (mem_univ g) (Real.zero_rpow hg)
    · rw [← Real.rpow_sum_of_pos h0, hθ1, Real.rpow_one]

include hθ1 in
/-- **No basket that costs as much at prices `p` is worth more (PROVED).**
`CoreGoods.basket_best` with the fixed list `CoreGoods.price N` generalised to any
positive `p`, by the same `CoreSectors.cd_costs` argument. -/
theorem basketAt_best {x : G → ℝ} (hx : ∀ g, 0 ≤ x g) {e : ℝ}
    (he : ∑ g, p g * x g ≤ e) : CoreGoods.comp θ x ≤ worthAt p θ * e := by
  set X : G → ℝ := fun g => if θ g = 0 then 1 else θ g / p g with hX
  have hX0 : ∀ g, 0 < X g := fun g => by
    simp only [hX]
    split_ifs with h
    · exact one_pos
    · exact div_pos ((hθ g).lt_of_ne' h) (hp g)
  have h1 := CoreSectors.cd_costs (B := 1) one_pos hθ hθ1 hX0 hx
  have h2 : ∏ g, X g ^ θ g = worthAt p θ := prod_congr rfl fun g _ => by
    simp only [hX]
    split_ifs with h
    · rw [h, Real.rpow_zero, Real.rpow_zero]
    · rfl
  rw [h2, one_mul, one_mul] at h1
  refine h1.trans ?_
  calc _ ≤ ∑ g, worthAt p θ * (p g * x g) := sum_le_sum fun g _ => ?_
    _ = worthAt p θ * ∑ g, p g * x g := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left he (worthAt_pos hp hθ).le
  have hw := (worthAt_pos hp hθ).le
  simp only [hX]
  split_ifs with h
  · rw [h]; simp only [zero_mul, zero_div]
    exact mul_nonneg hw (mul_nonneg (hp g).le (hx g))
  · refine le_of_eq ?_
    field_simp

include hθ1 in
/-- **Least expenditure at prices `p` (PROVED).** Any basket reaching composite
`u` costs at least `u / worthAt p θ` at prices `p`. -/
theorem expenditure_lower {x : G → ℝ} (hx : ∀ g, 0 ≤ x g) {u : ℝ}
    (hu : u ≤ CoreGoods.comp θ x) : u / worthAt p θ ≤ ∑ g, p g * x g := by
  have hw := worthAt_pos hp hθ
  rw [div_le_iff₀ hw, mul_comm]
  exact hu.trans (basketAt_best hp hθ hθ1 hx le_rfl)

include hθ1 in
/-- **The expenditure bound is attained (PROVED).** Spending exactly
`u / worthAt p θ` on `basketAt` reaches composite `u`, so with
`expenditure_lower` that is the exact least expenditure at prices `p`. -/
theorem expenditure_attained {u : ℝ} (hu : 0 ≤ u) :
    ∑ g, p g * basketAt p θ (u / worthAt p θ) g = u / worthAt p θ ∧
      CoreGoods.comp θ (basketAt p θ (u / worthAt p θ)) = u := by
  have hw := worthAt_pos hp hθ
  obtain ⟨-, hcost, hcomp⟩ :=
    basketAt_ok hp hθ hθ1 (div_nonneg hu hw.le)
  exact ⟨hcost, by rw [hcomp, mul_comm, div_mul_cancel₀ u hw.ne']⟩

end Basket

/-! ## The fixed list is the special case -/

/-- At the fixed list, `worthAt` is `CoreGoods.worth`. -/
theorem worthAt_price (N : CoreGoods.Goods G I) (j : I) :
    worthAt (CoreGoods.price N) (N.θ j) = CoreGoods.worth N j := rfl

/-- At the fixed list, `basketAt` is `CoreGoods.basket`. -/
theorem basketAt_price (N : CoreGoods.Goods G I) (j : I) (e : ℝ) :
    basketAt (CoreGoods.price N) (N.θ j) e = CoreGoods.basket N j e := rfl

/-- **`CoreGoods.basket_best` recovered from the generalisation (PROVED).** -/
theorem basket_best_at_fixed {N : CoreGoods.Goods G I} (r : CoreGoods.GoodsReg N) (j : I)
    {x : G → ℝ} (hx : ∀ g, 0 ≤ x g) {e : ℝ}
    (he : ∑ g, CoreGoods.price N g * x g ≤ e) :
    CoreGoods.comp (N.θ j) x ≤ CoreGoods.worth N j * e := by
  have h := basketAt_best (fun g => CoreGoods.price_pos r g) (r.θ_nonneg j) (r.θ_sum j) hx he
  rwa [worthAt_price] at h

/-! ## Baskets at a node's own prices -/

section Node

variable {Nd : Type*} {p : Nd → G → ℝ} {θ : G → ℝ}

/-- **Best basket at every node (PROVED).** With node prices `p n`, at each node no
basket costing at most `e n` beats composite `worthAt (p n) θ * e n`. -/
theorem node_basket_best (hp : ∀ n g, 0 < p n g) (hθ : ∀ g, 0 ≤ θ g)
    (hθ1 : ∑ g, θ g = 1) {x : Nd → G → ℝ} (hx : ∀ n g, 0 ≤ x n g)
    {e : Nd → ℝ} (he : ∀ n, ∑ g, p n g * x n g ≤ e n) (n : Nd) :
    CoreGoods.comp θ (x n) ≤ worthAt (p n) θ * e n :=
  basketAt_best (hp n) hθ hθ1 (hx n) (he n)

/-- **Expenditure at every node (PROVED).** Reaching composite `u n` at node `n`
costs at least `u n / worthAt (p n) θ` there; the divisor is the node's own worth,
which is exactly what a fixed price list would wrongly hold constant. -/
theorem node_expenditure_lower (hp : ∀ n g, 0 < p n g) (hθ : ∀ g, 0 ≤ θ g)
    (hθ1 : ∑ g, θ g = 1) {x : Nd → G → ℝ} (hx : ∀ n g, 0 ≤ x n g)
    {u : Nd → ℝ} (hu : ∀ n, u n ≤ CoreGoods.comp θ (x n)) (n : Nd) :
    u n / worthAt (p n) θ ≤ ∑ g, p n g * x n g :=
  expenditure_lower (hp n) hθ hθ1 (hx n) (hu n)

end Node

/-! ## The sector prices at capital `K`, and the counterexample -/

/-- The sector prices of `CoreSectors.twoN` when the economy has capital `K`,
labour `L` and compute `C`, in units of the final good: the price list of
`CoreSectors.price_moves`. -/
noncomputable def sectorPrice (K L C : ℝ) (g : Fin 2) : ℝ :=
  CoreSectors.price CoreSectors.twoN
    (CoreFirms.final CoreSectors.twoN.θ (CoreSectors.toFinal CoreSectors.twoN K L C)) K L C g

theorem final_twoN (K L C : ℝ) :
    CoreFirms.final CoreSectors.twoN.θ (CoreSectors.toFinal CoreSectors.twoN K L C)
      = CoreSectors.gross CoreSectors.twoN K L C 0 := by
  unfold CoreFirms.final CoreSectors.toFinal
  rw [Fin.prod_univ_two, CoreSectors.twoN_lam]
  simp [CoreSectors.twoN]

/-- **Good `0`'s sector price is `1` at every capital (PROVED).** It is the only
good in the final good, so it is the numéraire; hence a node rescaling of a fixed
list cannot absorb the movement of good `1`'s price. -/
theorem sectorPrice_zero (K L C : ℝ) : sectorPrice K L C 0 = 1 := by
  unfold sectorPrice CoreSectors.price
  rw [final_twoN, CoreSectors.twoN_lam]
  simp [div_self (CoreSectors.gross_pos CoreSectors.twoN K L C 0).ne']

theorem sectorPrice_pos {K L C : ℝ} (g : Fin 2) : 0 < sectorPrice K L C g := by
  unfold sectorPrice CoreSectors.price
  refine div_pos (mul_pos (CoreSectors.twoN_pos g) ?_)
    (CoreSectors.gross_pos CoreSectors.twoN K L C g)
  rw [final_twoN]
  exact CoreSectors.gross_pos CoreSectors.twoN K L C 0

/-- **Witness: good `1` is strictly cheaper at `K = 2` than at `K = 1`
(PROVED).** `CoreSectors.price_moves` at `K = 1`, `K' = 2`, `L = C = 1`. -/
theorem sectorPrice_one_lt : sectorPrice 2 1 1 1 < sectorPrice 1 1 1 1 := by
  unfold sectorPrice
  exact CoreSectors.price_moves (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Witness: spending is worth more at `K = 2` (PROVED).** With tastes
`![1/2, 1/2]`, `worthAt` at the sector prices is strictly larger at capital `2`
than at capital `1`, so by `expenditure_lower`/`expenditure_attained` the least
expenditure for any positive composite is strictly smaller there. A fixed price
list would give one worth, hence one expenditure, at both capitals. -/
theorem worthAt_sectorPrice_lt :
    worthAt (sectorPrice 1 1 1) ![1 / 2, 1 / 2]
      < worthAt (sectorPrice 2 1 1) ![1 / 2, 1 / 2] := by
  have e : ∀ K : ℝ, worthAt (sectorPrice K 1 1) ![1 / 2, 1 / 2]
      = ((1 / 2 : ℝ) / sectorPrice K 1 1 0) ^ (1 / 2 : ℝ)
        * ((1 / 2 : ℝ) / sectorPrice K 1 1 1) ^ (1 / 2 : ℝ) := fun K => by
    simp [worthAt, Fin.prod_univ_two]
  rw [e 1, e 2, sectorPrice_zero, sectorPrice_zero]
  refine mul_lt_mul_of_pos_left ?_ (Real.rpow_pos_of_pos (by norm_num) _)
  refine Real.rpow_lt_rpow
    (div_nonneg (by norm_num) (sectorPrice_pos (K := 1) (L := 1) (C := 1) 1).le) ?_ (by norm_num)
  exact div_lt_div_of_pos_left (by norm_num)
    (sectorPrice_pos (K := 2) (L := 1) (C := 1) 1) sectorPrice_one_lt

/-- **NEGATIVE: no fixed list is the sector prices at both capitals (PROVED).** -/
theorem fixed_price_NEGATIVE :
    ¬ ∃ q : Fin 2 → ℝ, q = sectorPrice 1 1 1 ∧ q = sectorPrice 2 1 1 := by
  rintro ⟨q, h1, h2⟩
  have h : sectorPrice 2 1 1 1 = sectorPrice 1 1 1 1 := by rw [← h2, ← h1]
  exact (ne_of_lt sectorPrice_one_lt) h

/-- **NEGATIVE: rescaling by node cannot save a fixed list (PROVED).** There are
no list `q` and scalars `c, d` with `c • q` the sector prices at `K = 1` and
`d • q` those at `K = 2`: good `0`'s price is `1` at both, forcing `c = d`, and
then good `1`'s prices would agree, against `sectorPrice_one_lt`. -/
theorem scaled_fixed_price_NEGATIVE :
    ¬ ∃ (q : Fin 2 → ℝ) (c d : ℝ),
      (∀ g, c * q g = sectorPrice 1 1 1 g) ∧ ∀ g, d * q g = sectorPrice 2 1 1 g := by
  rintro ⟨q, c, d, h1, h2⟩
  have h10 := h1 0
  have h20 := h2 0
  rw [sectorPrice_zero] at h10 h20
  have hq0 : q 0 ≠ 0 := fun h => by rw [h, mul_zero] at h10; exact one_ne_zero h10.symm
  have hcd : c = d := by
    have : c * q 0 = d * q 0 := by rw [h10, h20]
    exact mul_right_cancel₀ hq0 this
  have h11 := h1 1
  have h21 := h2 1
  rw [hcd] at h11
  exact (ne_of_lt sectorPrice_one_lt) (by rw [← h21, ← h11])

/-- **NEGATIVE: `CoreGoods.price N` is not the sector price list at both capitals
(PROVED).** For any goods `N` on the two sector goods, the one list of
`goods_loop` cannot equal the prices of the unlike sectors at `K = 1` and at
`K = 2`. -/
theorem goods_price_NEGATIVE (N : CoreGoods.Goods (Fin 2) I) :
    ¬ (CoreGoods.price N = sectorPrice 1 1 1 ∧ CoreGoods.price N = sectorPrice 2 1 1) :=
  fun h => fixed_price_NEGATIVE ⟨CoreGoods.price N, h.1, h.2⟩

/-- **NEGATIVE: nor up to a scalar at each capital (PROVED).** -/
theorem goods_price_scaled_NEGATIVE (N : CoreGoods.Goods (Fin 2) I) :
    ¬ ∃ c d : ℝ, (∀ g, c * CoreGoods.price N g = sectorPrice 1 1 1 g)
      ∧ ∀ g, d * CoreGoods.price N g = sectorPrice 2 1 1 g :=
  fun ⟨c, d, h1, h2⟩ => scaled_fixed_price_NEGATIVE ⟨CoreGoods.price N, c, d, h1, h2⟩

/-- **NEGATIVE, node form (PROVED).** Two nodes, capital `1` at one and `2` at the
other: no fixed list `q` with a scalar `c n` per node gives the sector prices at
both nodes. This is the form a join of `goods_loop` to `sector_loop` would need,
and it is false whenever capital differs between nodes in this way. -/
theorem fixed_price_node_NEGATIVE :
    ¬ ∃ (q : Fin 2 → ℝ) (c : Bool → ℝ),
      ∀ n g, c n * q g = sectorPrice (if n then 2 else 1) 1 1 g := by
  rintro ⟨q, c, h⟩
  refine scaled_fixed_price_NEGATIVE ⟨q, c false, c true, fun g => ?_, fun g => ?_⟩
  · simpa using h false g
  · simpa using h true g

/-- **NEGATIVE, node form for `CoreGoods.price N` (PROVED).** -/
theorem goods_price_node_NEGATIVE (N : CoreGoods.Goods (Fin 2) I) :
    ¬ ∃ c : Bool → ℝ,
      ∀ n g, c n * CoreGoods.price N g = sectorPrice (if n then 2 else 1) 1 1 g :=
  fun ⟨c, h⟩ => fixed_price_node_NEGATIVE ⟨CoreGoods.price N, c, h⟩

end CoreGoodsMovingPrices

#print axioms CoreGoodsMovingPrices.basketAt_ok
#print axioms CoreGoodsMovingPrices.basketAt_best
#print axioms CoreGoodsMovingPrices.expenditure_lower
#print axioms CoreGoodsMovingPrices.expenditure_attained
#print axioms CoreGoodsMovingPrices.basket_best_at_fixed
#print axioms CoreGoodsMovingPrices.node_basket_best
#print axioms CoreGoodsMovingPrices.node_expenditure_lower
#print axioms CoreGoodsMovingPrices.sectorPrice_zero
#print axioms CoreGoodsMovingPrices.sectorPrice_one_lt
#print axioms CoreGoodsMovingPrices.worthAt_sectorPrice_lt
#print axioms CoreGoodsMovingPrices.fixed_price_NEGATIVE
#print axioms CoreGoodsMovingPrices.scaled_fixed_price_NEGATIVE
#print axioms CoreGoodsMovingPrices.goods_price_NEGATIVE
#print axioms CoreGoodsMovingPrices.goods_price_node_NEGATIVE
