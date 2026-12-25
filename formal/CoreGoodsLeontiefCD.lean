/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods
import CoreSectors

/-!
# No fixed Leontief prices match unlike Cobb–Douglas sectors at two capital levels

Standalone draft. It imports `CoreGoods` and `CoreSectors` and proves nothing new
about either economy on its own; it only puts their price statements side by side.

## What the two files say

- In `CoreGoods`, a goods system `N` has fixed input amounts `N.A` and fixed value
  added `N.b`. Its one list of prices is `CoreGoods.price N`, and
  `CoreGoods.price_eq` says each price is the cost of its inputs plus value added:
  `price N h = ∑ g, price N g * N.A g h + N.b h`. Nothing in `A`, `b` or the price
  list depends on capital, which is why `CoreGoods.goods_loop` can carry the same
  prices at every node. That file already records the limit: its one list of prices
  needs the sectors' like technology.
- In `CoreSectors`, sector `h` makes its good by `CoreSectors.mk`, a Cobb–Douglas
  function of its capital, labour, compute and goods inputs, with sector parts
  `α h`, `ω h`, `γ h`, `M g h`. `CoreSectors.cd_costs` is the no-profit inequality
  behind the sector prices, and `CoreSectors.price_moves` proves that in the witness
  network `CoreSectors.twoN`, whose capital parts are unlike (`α 0 = 1/4`,
  `α 1 = 1/2`), the price of good `1` strictly falls as capital `K` grows, with
  labour and compute held fixed.

## PROVED here

- `bridge_at_one_level`: at any one capital level the Cobb–Douglas sector prices
  *can* be written as Leontief prices. The bridge goods system has `A = 0` and
  `b` equal to those sector prices, it meets `CoreGoods.GoodsReg`, its Leontief
  price list is exactly the sector price list, and `price_eq` holds for it.
- `no_fixed_leontief_two_levels` (**NEGATIVE**): no fixed goods system, whatever
  its `A` and `b`, has a price for good `1` equal to the sector price at two
  different capital levels. A fortiori its whole price list cannot match at both
  levels (`no_fixed_leontief_price_list_two_levels`).
- `no_fixed_cost_equation_two_levels` (**NEGATIVE**, cost form): no fixed
  productive `A` and fixed nonnegative `b` make the sector prices satisfy the
  Leontief cost equation `p h = ∑ g, p g * A g h + b h` at two capital levels.
  This is the form in which `price_eq` would have to hold level by level; it fails
  because a productive `A` has only one nonnegative price list for a given `b`
  (`HawkinsSimon.price_unique`), while the sector price of good `1` moves.
- `witness_numbers`: the same statements at the concrete levels `K = 1` and
  `K' = 2`, with `L = C = 1`.

## Limits

- This is about matching prices, not about which economy is right. It does not
  touch `goods_loop` (like technology, one price list, proved) or `sector_loop`
  (unlike parts, prices move, proved); it only shows the two price lists cannot be
  identified across capital levels when the capital parts are unlike.
- The bridge at one level uses `A = 0`: it records the sector prices as value
  added and claims no input structure. A bridge with the sectors' real input
  amounts at one level, and what then breaks first as `K` moves, is not attempted.
- Only good `1` of `twoN` is used, because `price_moves` is stated for it. The
  general statement for any network with unlike capital parts is OPEN here.
-/

namespace CoreGoodsLeontiefCD

open Finset

/-- The Cobb–Douglas sector prices of `twoN` when the economy has capital `K`,
labour `L` and compute `C`, in units of the final good. This is the price list of
`CoreSectors.price_moves`, named so it can be set against `CoreGoods.price`. -/
noncomputable def cdPrice (K L C : ℝ) : Fin 2 → ℝ :=
  CoreSectors.price CoreSectors.twoN
    (CoreFirms.final CoreSectors.twoN.θ (CoreSectors.toFinal CoreSectors.twoN K L C)) K L C

/-- The witness sectors have unlike capital parts, and sector `0` uses good `1`:
`α 0 = 1/4`, `α 1 = 1/2`, `M 1 0 = 1/4`, and only good `0` enters the final good. -/
theorem twoN_unlike :
    CoreSectors.twoN.α 0 = 1 / 4 ∧ CoreSectors.twoN.α 1 = 1 / 2 ∧
      CoreSectors.twoN.α 0 ≠ CoreSectors.twoN.α 1 ∧
      CoreSectors.twoN.M 1 0 = 1 / 4 ∧ CoreSectors.twoN.θ = ![1, 0] := by
  refine ⟨by norm_num [CoreSectors.twoN], by norm_num [CoreSectors.twoN], by norm_num,
    by norm_num [CoreSectors.twoN], rfl⟩

/-- What the sectors make, with the unlike capital exponents in the open. Sector
`1` uses no goods inputs; sector `0` uses good `1` with part `1/4`. -/
theorem mk_one (k l c : ℝ) (z : Fin 2 → ℝ) :
    CoreSectors.mk CoreSectors.twoN 1 k l c z
      = 16 * (k ^ (1 / 2 : ℝ) * l ^ (7 / 16 : ℝ) * c ^ (1 / 16 : ℝ)) := by
  unfold CoreSectors.mk
  rw [Fin.prod_univ_two]
  simp [CoreSectors.twoN] <;> ring

theorem mk_zero (k l c : ℝ) (z : Fin 2 → ℝ) :
    CoreSectors.mk CoreSectors.twoN 0 k l c z
      = 16 * (k ^ (1 / 4 : ℝ) * l ^ (7 / 16 : ℝ) * c ^ (1 / 16 : ℝ) * z 1 ^ (1 / 4 : ℝ)) := by
  unfold CoreSectors.mk
  rw [Fin.prod_univ_two]
  simp [CoreSectors.twoN] <;> ring

/-- Sector prices are positive at positive capital, labour and compute. -/
theorem cdPrice_pos {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (g : Fin 2) :
    0 < cdPrice K L C g := by
  have hY : 0 < CoreFirms.final CoreSectors.twoN.θ
      (CoreSectors.toFinal CoreSectors.twoN K L C) := by
    rw [CoreSectors.final_gross CoreSectors.twoN_reg CoreSectors.twoN_pos hK hL hC]
    unfold CoreFirms.make
    exact mul_pos (Real.exp_pos _)
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hK _) (Real.rpow_pos_of_pos hL _))
        (Real.rpow_pos_of_pos hC _))
  unfold cdPrice CoreSectors.price
  exact div_pos (mul_pos (CoreSectors.twoN_pos g) hY)
    (CoreSectors.gross_pos CoreSectors.twoN K L C g)

/-- **The sector price of good `1` moves with capital (PROVED, restated).** This is
`CoreSectors.price_moves` under the name `cdPrice`: more capital, same labour and
compute, a strictly lower price for the good whose sector needs more capital. -/
theorem cdPrice_one_moves {K K' L C : ℝ} (hK : 0 < K) (hKK : K < K') (hL : 0 < L)
    (hC : 0 < C) : cdPrice K' L C 1 < cdPrice K L C 1 :=
  CoreSectors.price_moves hK hKK hL hC

/-! ## The bridge at one capital level -/

/-- The Leontief goods system that records the sector prices at one capital level
as value added: no goods inputs (`A = 0`), `b` the sector price list at `K`, equal
tastes, and every basket one unit of good `0` at its sector price. -/
noncomputable def bridgeGoods (K L C : ℝ) : CoreGoods.Goods (Fin 2) (Fin 2) where
  A := 0
  b := cdPrice K L C
  θ := fun _ => ![1 / 2, 1 / 2]
  cap := ![1 / cdPrice K L C 0, 0]
  chip := ![1 / cdPrice K L C 0, 0]
  run := ![1 / cdPrice K L C 0, 0]
  adm := ![1 / cdPrice K L C 0, 0]

/-- The bridge system's Leontief price list is the sector price list at `K`. -/
theorem bridge_price (K L C : ℝ) :
    CoreGoods.price (bridgeGoods K L C) = cdPrice K L C := by
  have h : CoreGoods.price (bridgeGoods K L C)
      = (1 - (0 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)⁻¹ *ᵥ cdPrice K L C := rfl
  rw [h]
  simp

/-- The bridge system meets everything `CoreGoods` asks of a goods system. -/
theorem bridge_reg {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    CoreGoods.GoodsReg (bridgeGoods K L C) := by
  have hp0 : cdPrice K L C 0 ≠ 0 := (cdPrice_pos hK hL hC 0).ne'
  have hnn : ∀ g : Fin 2, 0 ≤ (bridgeGoods K L C).cap g := by
    intro g
    fin_cases g
    · show 0 ≤ 1 / cdPrice K L C 0
      exact one_div_nonneg.mpr (cdPrice_pos hK hL hC 0).le
    · norm_num [bridgeGoods]
  have hone : ∑ g, CoreGoods.price (bridgeGoods K L C) g * (bridgeGoods K L C).cap g = 1 := by
    rw [bridge_price, Fin.sum_univ_two]
    simp [bridgeGoods, mul_one_div_cancel hp0]
  exact
    { prod := ⟨fun i j => by simp [bridgeGoods], fun _ => 1, fun _ => one_pos,
        fun i => by simp [bridgeGoods, Matrix.mulVec, Matrix.dotProduct]⟩
      b_pos := fun g => cdPrice_pos hK hL hC g
      θ_nonneg := fun _ g => by fin_cases g <;> norm_num [bridgeGoods]
      θ_sum := fun _ => by simp [bridgeGoods, Fin.sum_univ_two] <;> norm_num
      cap_nonneg := hnn
      cap_one := hone
      chip_nonneg := hnn
      chip_one := hone
      run_nonneg := hnn
      run_one := hone
      adm_nonneg := hnn
      adm_one := hone }

/-- **Exact bridge at one level (PROVED).** At any one capital level the sector
prices are Leontief prices of a goods system meeting `GoodsReg`, and they satisfy
the cost equation of `CoreGoods.price_eq` there. -/
theorem bridge_at_one_level {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    CoreGoods.GoodsReg (bridgeGoods K L C) ∧
      CoreGoods.price (bridgeGoods K L C) = cdPrice K L C ∧
      ∀ h, cdPrice K L C h
        = ∑ g, cdPrice K L C g * (bridgeGoods K L C).A g h + (bridgeGoods K L C).b h := by
  refine ⟨bridge_reg hK hL hC, bridge_price K L C, fun h => ?_⟩
  have h1 := CoreGoods.price_eq (bridge_reg hK hL hC) h
  rw [bridge_price] at h1
  exact h1

/-! ## NEGATIVE: no fixed `A` and `b` across two capital levels -/

/-- **NEGATIVE (PROVED).** No fixed Leontief goods system — any fixed `A`, any
fixed `b`, any households — has a price for good `1` equal to the Cobb–Douglas
sector price at two different capital levels, labour and compute held fixed. Its
price list is one list; the sector price moves. No regularity is needed: the
statement is about `CoreGoods.price` itself. -/
theorem no_fixed_leontief_two_levels {I : Type*} (N : CoreGoods.Goods (Fin 2) I)
    {K K' L C : ℝ} (hK : 0 < K) (hKK : K < K') (hL : 0 < L) (hC : 0 < C) :
    ¬ (CoreGoods.price N 1 = cdPrice K L C 1 ∧
      CoreGoods.price N 1 = cdPrice K' L C 1) := by
  rintro ⟨h1, h2⟩
  have hm := cdPrice_one_moves hK hKK hL hC
  linarith

/-- **NEGATIVE (PROVED).** The whole price list cannot match at both levels either,
even for a goods system meeting `GoodsReg`, so even one whose prices satisfy
`CoreGoods.price_eq` and which `CoreGoods.goods_loop` could carry at every node. -/
theorem no_fixed_leontief_price_list_two_levels {I : Type*}
    (N : CoreGoods.Goods (Fin 2) I) (_r : CoreGoods.GoodsReg N)
    {K K' L C : ℝ} (hK : 0 < K) (hKK : K < K') (hL : 0 < L) (hC : 0 < C) :
    ¬ (CoreGoods.price N = cdPrice K L C ∧ CoreGoods.price N = cdPrice K' L C) := by
  rintro ⟨h1, h2⟩
  exact no_fixed_leontief_two_levels N hK hKK hL hC
    ⟨congrFun h1 1, congrFun h2 1⟩

/-- **NEGATIVE, cost form (PROVED).** No fixed productive input matrix `A` and
fixed nonnegative value added `b` make the sector prices satisfy the Leontief
cost equation `p h = ∑ g, p g * A g h + b h` — the equation of
`CoreGoods.price_eq` — at two different capital levels. One productive `A` and
one `b` have one nonnegative price list (`HawkinsSimon.price_unique`); the sector
price of good `1` is two different numbers at the two levels. -/
theorem no_fixed_cost_equation_two_levels {A : Matrix (Fin 2) (Fin 2) ℝ} {b : Fin 2 → ℝ}
    (hA : HawkinsSimon.Productive A) (hb : ∀ h, 0 ≤ b h)
    {K K' L C : ℝ} (hK : 0 < K) (hKK : K < K') (hL : 0 < L) (hC : 0 < C) :
    ¬ ((∀ h, cdPrice K L C h = ∑ g, cdPrice K L C g * A g h + b h) ∧
      (∀ h, cdPrice K' L C h = ∑ g, cdPrice K' L C g * A g h + b h)) := by
  rintro ⟨h1, h2⟩
  have key : ∀ {K₀ : ℝ}, 0 < K₀ →
      (∀ h, cdPrice K₀ L C h = ∑ g, cdPrice K₀ L C g * A g h + b h) →
      cdPrice K₀ L C = cdPrice K L C := by
    intro K₀ hK₀ hcost
    obtain ⟨p, -, huniq⟩ := HawkinsSimon.price_unique hA hb
    have e1 : cdPrice K₀ L C = p := huniq _
      ⟨fun g => (cdPrice_pos hK₀ hL hC g).le, funext fun h => by
        rw [hcost h]
        simp [Matrix.vecMul, Matrix.dotProduct]⟩
    have e2 : cdPrice K L C = p := huniq _
      ⟨fun g => (cdPrice_pos hK hL hC g).le, funext fun h => by
        rw [h1 h]
        simp [Matrix.vecMul, Matrix.dotProduct]⟩
    rw [e1, e2]
  have heq := congrFun (key (hK.trans hKK) h2) 1
  have hm := cdPrice_one_moves hK hKK hL hC
  linarith

/-- The bridge built at one level already fails at the other: its price for good
`1` is the sector price at `K`, which is not the sector price at any larger `K'`. -/
theorem bridge_fails_at_other_level {K K' L C : ℝ} (hK : 0 < K) (hKK : K < K')
    (hL : 0 < L) (hC : 0 < C) :
    CoreGoods.price (bridgeGoods K L C) 1 ≠ cdPrice K' L C 1 := by
  rw [bridge_price]
  have hm := cdPrice_one_moves hK hKK hL hC
  exact ne_of_gt hm

/-! ## Witness numbers -/

/-- **Witness (PROVED).** Capital `1` against capital `2`, labour and compute
`1`: the sector price of good `1` is strictly lower at the larger capital, the
bridge goods system at capital `1` matches it there and not at capital `2`, and
no fixed goods system matches it at both. -/
theorem witness_numbers :
    cdPrice 2 1 1 1 < cdPrice 1 1 1 1 ∧
      CoreGoods.GoodsReg (bridgeGoods 1 1 1) ∧
      CoreGoods.price (bridgeGoods 1 1 1) = cdPrice 1 1 1 ∧
      CoreGoods.price (bridgeGoods 1 1 1) 1 ≠ cdPrice 2 1 1 1 ∧
      ∀ N : CoreGoods.Goods (Fin 2) (Fin 2),
        ¬ (CoreGoods.price N 1 = cdPrice 1 1 1 1 ∧
          CoreGoods.price N 1 = cdPrice 2 1 1 1) := by
  refine ⟨cdPrice_one_moves one_pos (by norm_num) one_pos one_pos,
    bridge_reg one_pos one_pos one_pos, bridge_price 1 1 1,
    bridge_fails_at_other_level one_pos (by norm_num) one_pos one_pos,
    fun N => no_fixed_leontief_two_levels N one_pos (by norm_num) one_pos one_pos⟩

end CoreGoodsLeontiefCD

#print axioms CoreGoodsLeontiefCD.cdPrice_pos
#print axioms CoreGoodsLeontiefCD.cdPrice_one_moves
#print axioms CoreGoodsLeontiefCD.bridge_at_one_level
#print axioms CoreGoodsLeontiefCD.no_fixed_leontief_two_levels
#print axioms CoreGoodsLeontiefCD.no_fixed_leontief_price_list_two_levels
#print axioms CoreGoodsLeontiefCD.no_fixed_cost_equation_two_levels
#print axioms CoreGoodsLeontiefCD.witness_numbers
