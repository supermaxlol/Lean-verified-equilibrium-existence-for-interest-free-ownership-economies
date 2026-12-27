/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreSectors
import CoreReads

/-!
# Many goods, unlike tastes and unlike baskets in the core

Goods use each other up in fixed amounts (`A`), and capital, labour and compute add
value to each. Every sector adds its value with the core's technology. Households have
their own tastes over goods. Capital, compute, running compute and administration are
made of their own baskets of goods.

## PROVED

- `price_eq`, `gross_ok`: prices cover inputs and value added. Any final use that is
  not negative is made, and value added is the value of final use. They rest on
  `HawkinsSimon`.
- `basket_ok`, `basket_best`: the best basket for a household's tastes.
- `goods_node`: at a node of the core, every good is used up by named uses, the sectors'
  capital, labour and compute add up to the economy's, no firm of any size makes a
  profit, and each household has its best basket. It rests on
  `CoreFirms.core_no_profit` and `NodeLinks.goods`.
- `basket_eq`: plans and votes stand when they are made in baskets of goods.
- `lean_part`: the number `s < 1` that `Mix` needs, found from the core's band before
  any goods are named.
- `goods_loop`: the complete loop with no last date, with all of this at every node.
- `goods_witness`: yearly numbers, unlike households, and a cut that closes financing.
  Old capital is not kept up there (`closed_shrinks`), and `Mix` still holds.

## NEGATIVE

- `last_date_NEGATIVE`: drop `Mix`. Then old capital turns back into goods nobody eats, and
  no gross output serves the plans.
- `CoreSectors.price_moves`: with unlike parts of capital in the sectors, prices move
  with capital. So the one list of prices here needs the sectors' like technology.

## Limits

- All capital is one basket that moves freely between sectors from one date to the
  next. A sector's stock is only an account of its part. Stocks that stay where they
  were put are in `CoreSectors`, for goods that all go into one final good.
- Capital, labour and compute have the same parts in every sector's value added.
- Unlike parts AND unlike baskets together are OPEN. The price of a household's basket then
  moves with capital, and the core has one utility for all nodes.
- `Mix` asks every household to spend at least the part `s` on the goods of capital, at
  their worth in the basket. It is enough and not shown to be needed.
- Tastes are Cobb-Douglas, inputs are used in fixed amounts, and hours are fixed.
- The levy, the rent and claims are counted in units of value added.
-/

namespace CoreGoods

open Finset Filter Matrix HawkinsSimon
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteMarket CompleteLoopVoteEconomy CompleteLoopVoteTree
  CompleteLoopVoteTreeRange CompleteLoopVoteTight CompleteLoopVoteNode CompleteLoopVoteTreeChain
  CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin CrraGeneralSigma CoreFirms CoreJointTuple
open CompleteLoopTreeRangeInfinite (ich ipar_ich ich_of_par crraE crraE_eq)

/-! ## The goods -/

variable {G : Type*} [Fintype G] [DecidableEq G] {I : Type*}

/-- **Goods that use each other up, and households with their own tastes.** `A g h` is
what one unit of good `h` uses of good `g`, and `b h` the value that capital, labour
and compute add to it. `θ j g` is the part of its spending that household `j` puts on
good `g`. The other fields are baskets, in units of goods for each unit of value: for
new capital, new compute, running compute, and administration. -/
structure Goods (G I : Type*) where
  A : Matrix G G ℝ
  b : G → ℝ
  θ : I → G → ℝ
  cap : G → ℝ
  chip : G → ℝ
  run : G → ℝ
  adm : G → ℝ

/-- **Prices**: each good costs what it uses up and the value added to it. -/
noncomputable def price (N : Goods G I) : G → ℝ := (1 - N.Aᵀ)⁻¹ *ᵥ N.b

/-- What goods, tastes and baskets have to meet. Each basket is worth one. -/
structure GoodsReg (N : Goods G I) : Prop where
  prod : Productive N.A
  b_pos : ∀ h, 0 < N.b h
  θ_nonneg : ∀ j g, 0 ≤ N.θ j g
  θ_sum : ∀ j, ∑ g, N.θ j g = 1
  cap_nonneg : ∀ g, 0 ≤ N.cap g
  cap_one : ∑ g, price N g * N.cap g = 1
  chip_nonneg : ∀ g, 0 ≤ N.chip g
  chip_one : ∑ g, price N g * N.chip g = 1
  run_nonneg : ∀ g, 0 ≤ N.run g
  run_one : ∑ g, price N g * N.run g = 1
  adm_nonneg : ∀ g, 0 ≤ N.adm g
  adm_one : ∑ g, price N g * N.adm g = 1

/-- **Tastes lean enough to the goods that capital is made of.** Every household spends
on each of them at least the part `s` of what the good is worth in the basket of
capital. Capital that is not carried on turns back into its goods, and somebody has to
eat them. -/
def Mix (s : ℝ) (N : Goods G I) : Prop := ∀ j g, s * (price N g * N.cap g) ≤ N.θ j g

section Algebra

variable {N : Goods G I} (r : GoodsReg N)
include r

/-- The price of a good is the cost of its inputs and the value added. -/
theorem price_eq (h : G) : price N h = ∑ g, price N g * N.A g h + N.b h := by
  have := congrFun (one_sub_mulVec_inv (productive_transpose r.prod) N.b) h
  rw [sub_mulVec, one_mulVec, Pi.sub_apply] at this
  have e : (N.Aᵀ *ᵥ price N) h = ∑ g, price N g * N.A g h := by
    simp only [mulVec, dotProduct, transpose_apply]
    exact sum_congr rfl fun g _ => mul_comm _ _
  change price N h - (N.Aᵀ *ᵥ price N) h = N.b h at this
  linarith

theorem price_pos (h : G) : 0 < price N h := by
  rw [price_eq r]
  have h0 := inv_mulVec_nonneg (productive_transpose r.prod) fun g => (r.b_pos g).le
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun g _ => mul_nonneg (h0 g) (r.prod.1 g h)) (r.b_pos h)

/-- Gross output for a final use `d`. -/
noncomputable def _root_.CoreGoods.gross (N : Goods G I) (d : G → ℝ) : G → ℝ := (1 - N.A)⁻¹ *ᵥ d

/-- **Every good is used up, and value added is the value of final use (PROVED).** -/
theorem gross_ok {d : G → ℝ} (hd : ∀ g, 0 ≤ d g) :
    (∀ g, 0 ≤ gross N d g) ∧ (∀ g, gross N d g = ∑ h, N.A g h * gross N d h + d g) ∧
      ∑ h, N.b h * gross N d h = ∑ g, price N g * d g := by
  have h1 := inv_mulVec_nonneg r.prod hd
  have h2 : ∀ g, gross N d g = ∑ h, N.A g h * gross N d h + d g := fun g => by
    have := congrFun (one_sub_mulVec_inv r.prod d) g
    rw [sub_mulVec, one_mulVec, Pi.sub_apply] at this
    change gross N d g - ∑ h, N.A g h * gross N d h = d g at this
    linarith
  refine ⟨h1, h2, ?_⟩
  have e1 : ∀ h, N.b h = price N h - ∑ g, price N g * N.A g h := fun h => by
    linarith [price_eq r h]
  have e2 : ∀ g, d g = gross N d g - ∑ h, N.A g h * gross N d h := fun g => by linarith [h2 g]
  calc ∑ h, N.b h * gross N d h
      = ∑ h, price N h * gross N d h - ∑ h, ∑ g, price N g * N.A g h * gross N d h := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun h _ => by rw [e1, sub_mul, sum_mul]
    _ = ∑ h, price N h * gross N d h - ∑ g, ∑ h, price N g * N.A g h * gross N d h := by
        rw [sum_comm (f := fun h g => price N g * N.A g h * gross N d h)]
    _ = _ := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun g _ => ?_
        rw [e2 g, mul_sub, mul_sum]
        congr 1
        exact sum_congr rfl fun h _ => by ring

end Algebra

/-! ## A household's spending -/

/-- The composite of a basket at tastes `θ`. -/
noncomputable def comp (θ x : G → ℝ) : ℝ := ∏ g, x g ^ θ g

/-- What one unit of spending is worth. -/
noncomputable def worth (N : Goods G I) (j : I) : ℝ := ∏ g, (N.θ j g / price N g) ^ N.θ j g

/-- The basket that `e` units of spending buy. -/
noncomputable def basket (N : Goods G I) (j : I) (e : ℝ) (g : G) : ℝ := N.θ j g * e / price N g

section Spend

variable {N : Goods G I} (r : GoodsReg N) (j : I)
include r

theorem worth_pos : 0 < worth N j := prod_pos fun g _ => by
  rcases (r.θ_nonneg j g).eq_or_lt with h | h
  · rw [← h, Real.rpow_zero]; exact one_pos
  · exact Real.rpow_pos_of_pos (div_pos h (price_pos r g)) _

theorem basket_ok {e : ℝ} (he : 0 ≤ e) : (∀ g, 0 ≤ basket N j e g) ∧
    ∑ g, price N g * basket N j e g = e ∧ comp (N.θ j) (basket N j e) = worth N j * e := by
  refine ⟨fun g => div_nonneg (mul_nonneg (r.θ_nonneg j g) he) (price_pos r g).le, ?_, ?_⟩
  · have : ∀ g, price N g * basket N j e g = N.θ j g * e := fun g => by
      unfold basket; have := (price_pos r g).ne'; field_simp
    simp only [this]; rw [← sum_mul, r.θ_sum, one_mul]
  · unfold comp worth basket
    have : ∀ g, (N.θ j g * e / price N g) ^ N.θ j g
        = (N.θ j g / price N g) ^ N.θ j g * e ^ N.θ j g := fun g => by
      rw [show N.θ j g * e / price N g = N.θ j g / price N g * e by ring,
        Real.mul_rpow (div_nonneg (r.θ_nonneg j g) (price_pos r g).le) he]
    simp only [this]
    rw [prod_mul_distrib]
    congr 1
    rcases he.eq_or_lt with h | h
    · subst h
      obtain ⟨g, hg⟩ : ∃ g, N.θ j g ≠ 0 := by
        by_contra hn
        push Not at hn
        have := r.θ_sum j
        simp [hn] at this
      exact prod_eq_zero (mem_univ g) (Real.zero_rpow hg)
    · rw [← Real.rpow_sum_of_pos h, r.θ_sum, Real.rpow_one]

/-- **No basket that costs as much is worth more (PROVED).** -/
theorem basket_best {x : G → ℝ} (hx : ∀ g, 0 ≤ x g) {e : ℝ} (he : ∑ g, price N g * x g ≤ e) :
    comp (N.θ j) x ≤ worth N j * e := by
  set X : G → ℝ := fun g => if N.θ j g = 0 then 1 else N.θ j g / price N g with hX
  have hX0 : ∀ g, 0 < X g := fun g => by
    simp only [hX]
    split_ifs with h
    · exact one_pos
    · exact div_pos ((r.θ_nonneg j g).lt_of_ne' h) (price_pos r g)
  have h1 := CoreSectors.cd_costs (B := 1) one_pos (r.θ_nonneg j) (r.θ_sum j) hX0 hx
  have h2 : ∏ g, X g ^ N.θ j g = worth N j := prod_congr rfl fun g _ => by
    simp only [hX]
    split_ifs with h
    · rw [h, Real.rpow_zero, Real.rpow_zero]
    · rfl
  rw [h2, one_mul, one_mul] at h1
  refine h1.trans ?_
  calc _ ≤ ∑ g, worth N j * (price N g * x g) := sum_le_sum fun g _ => ?_
    _ = worth N j * ∑ g, price N g * x g := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left he (worth_pos r j).le
  have hp := price_pos r g
  have hw := (worth_pos r j).le
  simp only [hX]
  split_ifs with h
  · rw [h]; simp only [zero_mul, zero_div]; exact mul_nonneg hw (mul_nonneg hp.le (hx g))
  · refine le_of_eq ?_
    field_simp

end Spend

/-! ## The goods at a node of the core -/

section Node

variable {Nd κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **Final use of a good at a node**: what households eat, new capital less what is left
of the old, new compute, running compute, and administration. -/
noncomputable def finalUse (N : Goods G I) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)
    (n : Nd) (g : G) : ℝ :=
  ∑ j, basket N j (eats V z a j n) g + N.cap g * (z n 0 - (1 - V.P.δ) * kN V plain z n)
    + N.chip g * iN V plain z n + N.run g * (V.prod.uc * used V z n)
    + N.adm g * (V.lam n * yN V plain z n)

/-- Gross output of a good at a node. -/
noncomputable def made (N : Goods G I) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)
    (n : Nd) : G → ℝ := gross N (finalUse N V z a n)

/-- The part of all value added that a sector adds. -/
noncomputable def part (N : Goods G I) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)
    (n : Nd) (h : G) : ℝ := N.b h * made N V z a n h / yN V plain z n

/-- **The goods, the sectors and the prices at one node.** -/
structure GoodsNode (N : Goods G I) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) :
    Prop where
  /-- no good is made in a negative amount -/
  nonneg : ∀ g, 0 ≤ made N V z a n g
  /-- good by good: made, with what is left of old capital, is used up by the sectors,
  eaten, or goes to capital, compute and administration -/
  goods : ∀ g, made N V z a n g + N.cap g * ((1 - V.P.δ) * kN V plain z n)
    = ∑ h, N.A g h * made N V z a n h + ∑ j, basket N j (eats V z a j n) g + N.cap g * z n 0
      + N.chip g * iN V plain z n + N.run g * (V.prod.uc * used V z n)
      + N.adm g * (V.lam n * yN V plain z n)
  /-- the sectors' parts of capital, labour and compute add up to one -/
  parts : (∀ h, 0 ≤ part N V z a n h) ∧ ∑ h, part N V z a n h = 1
  /-- each sector adds its value with its own capital, labour and compute, by the core's
  technology -/
  sector : ∀ h, make V.P.A V.P.α (1 - V.P.α - V.P.γ) V.P.γ (part N V z a n h * kN V plain z n)
      (part N V z a n h * V.P.Lbar) (part N V z a n h * used V z n) = N.b h * made N V z a n h
  /-- no firm of any size in any sector makes more than its costs -/
  no_profit : ∀ h x k l c, 0 ≤ k → 0 ≤ l → 0 ≤ c →
    N.b h * x ≤ make V.P.A V.P.α (1 - V.P.α - V.P.γ) V.P.γ k l c →
    price N h * x ≤ ∑ g, price N g * (N.A g h * x)
      + (V.P.α * yN V plain z n / kN V plain z n * k
        + (1 - V.P.α - V.P.γ) * yN V plain z n / V.P.Lbar * l + priceC V z n * c)
  /-- each household's basket costs what it spends, and none that costs as much is better -/
  basket : ∀ j, ∑ g, price N g * basket N j (eats V z a j n) g = eats V z a j n ∧
    ∀ x : G → ℝ, (∀ g, 0 ≤ x g) → ∑ g, price N g * x g ≤ eats V z a j n →
      comp (N.θ j) x ≤ comp (N.θ j) (basket N j (eats V z a j n))

/-- A firm with constant returns, `t` times as large. -/
theorem make_scale {A α ω γ k l c t : ℝ} (h1 : α + ω + γ = 1) (ht : 0 < t) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hc : 0 ≤ c) :
    make A α ω γ (t * k) (t * l) (t * c) = t * make A α ω γ k l c := by
  unfold make
  rw [Real.mul_rpow ht.le hk, Real.mul_rpow ht.le hl, Real.mul_rpow ht.le hc]
  have : t ^ α * t ^ ω * t ^ γ = t := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, h1, Real.rpow_one]
  linear_combination (A * k ^ α * l ^ ω * c ^ γ) * this

/-- **Enough is eaten of what old capital is made of (PROVED).** -/
theorem final_nonneg {N : Goods G I} (r : GoodsReg N) {V : VTree Nd I κ J} {z : Plan Nd}
    {a : I → Nd → ℝ} {n : Nd} {s : ℝ} (hm : Mix s N) (hY : 0 ≤ yN V plain z n)
    (hlam : 0 ≤ V.lam n) (hi : 0 ≤ iN V plain z n) (hu : 0 ≤ V.prod.uc * used V z n)
    (he : ∀ j, 0 ≤ eats V z a j n)
    (hs : (1 - V.P.δ) * kN V plain z n - z n 0 ≤ s * ∑ j, eats V z a j n) (g : G) :
    0 ≤ finalUse N V z a n g := by
  have hp := price_pos r g
  have h1 : N.cap g * (s * ∑ j, eats V z a j n) ≤ ∑ j, basket N j (eats V z a j n) g := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j _ => ?_
    unfold basket
    rw [le_div_iff₀ hp]
    have := mul_le_mul_of_nonneg_right (hm j g) (he j)
    linarith
  have h2 := mul_le_mul_of_nonneg_left hs (r.cap_nonneg g)
  have h3 := mul_nonneg (r.chip_nonneg g) hi
  have h4 := mul_nonneg (r.run_nonneg g) hu
  have h5 := mul_nonneg (r.adm_nonneg g) (mul_nonneg hlam hY)
  unfold finalUse
  linarith

/-- **Many goods at a node of the core (PROVED).** -/
theorem goods_node {N : Goods G I} (r : GoodsReg N) {V : VTree Nd I κ J} {z : Plan Nd}
    {a : I → Nd → ℝ} {n : Nd} {lbar s : ℝ} (b : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P)
    (h : NodeLinks V z a n) (hlam : 0 ≤ V.lam n) (hm : Mix s N) (he : ∀ j, 0 ≤ eats V z a j n)
    (hs : (1 - V.P.δ) * kN V plain z n - z n 0 ≤ s * ∑ j, eats V z a j n) :
    GoodsNode N V z a n := by
  have hK := h.owned.1
  have hu : 0 < used V z n := lt_min (b.mreg.D_pos hK) h.room
  have hY : 0 < yN V plain z n := b.mreg.Y_pos h.room hK
  obtain ⟨hf, hfull⟩ := core_no_profit b hprod h
  have hsh : V.P.α + (1 - V.P.α - V.P.γ) + V.P.γ = 1 := by ring
  have hd := final_nonneg r hm hY.le hlam h.capacity.1 (mul_pos b.mreg.uc_pos hu).le he hs
  obtain ⟨g1, g2, g3⟩ := gross_ok r hd
  have hval : ∑ h, N.b h * made N V z a n h = yN V plain z n := by
    refine g3.trans ?_
    have e : ∀ g, price N g * finalUse N V z a n g
        = ∑ j, price N g * basket N j (eats V z a j n) g
          + price N g * N.cap g * (z n 0 - (1 - V.P.δ) * kN V plain z n)
          + price N g * N.chip g * iN V plain z n + price N g * N.run g * (V.prod.uc * used V z n)
          + price N g * N.adm g * (V.lam n * yN V plain z n) := fun g => by
      unfold finalUse; rw [← mul_sum]; ring
    simp only [e, sum_add_distrib]
    rw [← sum_mul, ← sum_mul, ← sum_mul, ← sum_mul, r.cap_one, r.chip_one, r.run_one, r.adm_one,
      sum_comm]
    simp only [(basket_ok r _ (he _)).2.1]
    have := h.goods
    unfold used
    linarith
  refine ⟨g1, fun g => ?_, ⟨fun h => ?_, ?_⟩, fun h => ?_, fun h x k l c hk hl hc hx => ?_, fun j => ?_⟩
  · have := g2 g
    show gross N _ g + _ = _
    rw [this]
    show ∑ h, N.A g h * made N V z a n h + finalUse N V z a n g + _ = _
    unfold finalUse; ring
  · exact div_nonneg (mul_nonneg (r.b_pos h).le (g1 h)) hY.le
  · unfold part; rw [← sum_div, hval, div_self hY.ne']
  · have hL := b.reg.Lbar_pos
    have hpt : part N V z a n h * yN V plain z n = N.b h * made N V z a n h :=
      div_mul_cancel₀ _ hY.ne'
    rcases (show 0 ≤ part N V z a n h from
      div_nonneg (mul_nonneg (r.b_pos h).le (g1 h)) hY.le).eq_or_lt with h0 | h0
    · rw [← hpt, ← h0]
      unfold make
      simp only [zero_mul]
      rw [Real.zero_rpow b.reg.α_pos.ne']; ring
    · rw [make_scale hsh h0 hK.le hL.le hu.le, hfull, hpt]
  · have h1 := hx.trans (hf k l c hk hl hc)
    have h2 := price_eq r h
    have h3 : price N h * x = ∑ g, price N g * (N.A g h * x) + N.b h * x := by
      rw [h2, add_mul, sum_mul]
      congr 1
      exact sum_congr rfl fun g _ => by ring
    rw [h3]; linarith
  · obtain ⟨-, k2, k3⟩ := basket_ok r j (he j)
    exact ⟨k2, fun x hx hc => by rw [k3]; exact basket_best r j hx hc⟩

end Node

/-! ## No last date -/

section Loop

universe u

variable {S : Type u} [Fintype S] {κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **A plan of claims and baskets that household `j` can pay for**, at incomes `y'`. -/
structure Affords (N : Goods G I) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
    (y' : I → IHist S → ℝ) (j : I) (b : IHist S → ℝ) (q : IHist S → G → ℝ) : Prop where
  limits : Limits (W.house c) j b
  nonneg : ∀ n g, 0 ≤ q n g
  pay : ∀ n, ∑ g, price N g * q n g ≤ cN (W.house c) (W.r c z) y' j b n
  pos : ∀ n, 0 < comp (N.θ j) (q n)

/-- What a plan of baskets is worth to depth `T`. -/
noncomputable def valB (N : Goods G I) (W : VInf S I κ J) (j : I) (q : IHist S → G → ℝ) (T : ℕ) : ℝ :=
  dsum T fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (comp (N.θ j) (q n))

/-- The baskets household `j` buys in equilibrium. -/
noncomputable def own (N : Goods G I) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) (j : I) (n : IHist S) : G → ℝ :=
  basket N j (cN (W.house c) (W.r c z) (W.y c z) j (a j) n)

/-- Household `j` gains, in baskets, when its incomes become `y'`. -/
def GainsB (N : Goods G I) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (j : I) (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ b q, Affords N W c z y' j b q ∧ (∀ k, ¬ Below (itree S) n k → b k = a j k) ∧
    ∃ η > 0, ∃ᶠ T in atTop, valB N W j (own N W c z a j) T + η ≤ valB N W j q T

/-- A decisive coalition whose members all gain in baskets. -/
def MovesB (N : Goods G I) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ)
    (n : IHist S) (y' : I → IHist S → ℝ) : Prop :=
  ∃ F : Finset I, VotingPower.Decisive ((W.rl n).weights (xN (W.full c) plain z a n)) (W.rl n).quota F ∧
    ∀ i ∈ F, GainsB N W c z a i n y'

/-- **Plans and votes in baskets of goods.** Every household can pay for its plan of
claims and baskets, and the plan catches up with every other it can pay for. No
decisive coalition gains from another split or another investment share. -/
structure BasketEq (N : Goods G I) (W : VInf S I κ J) (c : ℝ) (z : Plan (IHist S))
    (a : I → IHist S → ℝ) : Prop where
  pays : ∀ j, Affords N W c z (W.y c z) j (a j) (own N W c z a j)
  best : ∀ j b q, Affords N W c z (W.y c z) j b q → ∀ ε > 0, ∀ᶠ T in atTop,
    valB N W j q T ≤ valB N W j (own N W c z a j) T + ε
  split_unbeaten : ∀ n, ∀ τ ∈ Set.Icc (W.lo n) (W.hi n),
    ¬ MovesB N W c z a n (ySplit (W.full c) plain z a n τ)
  invest_unbeaten : ∀ n, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
    ¬ MovesB N W c z a n (yInv (W.full c) plain z a n θ)

theorem crra_mul {σ w e : ℝ} (hσ : 1 < σ) (hw : 0 < w) (he : 0 < e) :
    crraUtility σ (w * e) = w ^ (1 - σ) * crraUtility σ e + crraUtility σ w := by
  unfold crraUtility
  rw [Real.mul_rpow hw.le he.le]
  have : 1 - σ ≠ 0 := by linarith
  field_simp; ring

theorem crra_le {σ x y : ℝ} (hσ : 1 < σ) (hx : 0 < x) (h : x ≤ y) :
    crraUtility σ x ≤ crraUtility σ y := by
  unfold crraUtility
  exact div_le_div_of_nonpos_of_le (by linarith)
    (sub_le_sub_right (Real.rpow_le_rpow_of_nonpos hx h (by linarith)) 1)

variable {N : Goods G I} (r : GoodsReg N) {W : VInf S I κ J} {lbar : ℝ} (b0 : VoteBase W.toVData lbar)
  (hpr : ∀ n, 0 < W.pr n) {c : ℝ} {z : Plan (IHist S)} {a : I → IHist S → ℝ}
include r b0 hpr

/-- **What a plan of baskets is worth, in terms of its spending (PROVED).** -/
theorem valB_le {y' : I → IHist S → ℝ} {j : I} {b : IHist S → ℝ} {q : IHist S → G → ℝ}
    (hq : Affords N W c z y' j b q) : (∀ n, 0 < cN (W.house c) (W.r c z) y' j b n) ∧
    ∀ T, valB N W j q T ≤ worth N j ^ (1 - W.σ j) * valN (W.at c z y') 0 j b T
      + dsum T (fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (worth N j)) := by
  have hw := worth_pos r j
  have hle : ∀ n, comp (N.θ j) (q n) ≤ worth N j * cN (W.house c) (W.r c z) y' j b n := fun n =>
    basket_best r j (hq.nonneg n) (hq.pay n)
  have hc : ∀ n, 0 < cN (W.house c) (W.r c z) y' j b n := fun n =>
    pos_of_mul_pos_right ((hq.pos n).trans_le (hle n)) hw.le
  refine ⟨hc, fun T => ?_⟩
  unfold valB valN
  rw [← dsum_cmul, ← CompleteLoopTreeGain.dsum_add]
  refine dsum_mono' (fun n => ?_) T
  have h0 : 0 ≤ W.P.β j ^ n.1 * W.pr n := (mul_pos (pow_pos (b0.reg.β_pos j) _) (hpr n)).le
  refine (mul_le_mul_of_nonneg_left (crra_le (b0.σ_gt_one j) (hq.pos n) (hle n)) h0).trans
    (le_of_eq ?_)
  rw [crra_mul (b0.σ_gt_one j) hw (hc n)]
  show _ = _ * (W.P.β j ^ n.1 * W.pr n * crraE (W.σ j) (cN (W.house c) (W.r c z) y' j b n)) + _
  rw [crraE_eq (hc n)]; ring

omit hpr b0 [Fintype S] in
theorem own_affords (hp : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n)
    (hl : ∀ j, Limits (W.house c) j (a j)) (j : I) :
    Affords N W c z (W.y c z) j (a j) (own N W c z a j) where
  limits := hl j
  nonneg := fun n => (basket_ok r j (hp j n).le).1
  pay := fun n => (basket_ok r j (hp j n).le).2.1.le
  pos := fun n => by
    show 0 < comp _ (basket N j _)
    rw [(basket_ok r j (hp j n).le).2.2]
    exact mul_pos (worth_pos r j) (hp j n)

omit hpr in
theorem own_val (hp : ∀ j n, 0 < cN (W.house c) (W.r c z) (W.y c z) j (a j) n) (j : I) (T : ℕ) :
    valB N W j (own N W c z a j) T
      = worth N j ^ (1 - W.σ j) * valN (W.at c z (W.y c z)) 0 j (a j) T
        + dsum T (fun n => W.P.β j ^ n.1 * W.pr n * crraUtility (W.σ j) (worth N j)) := by
  unfold valB valN
  rw [← dsum_cmul, ← CompleteLoopTreeGain.dsum_add]
  refine dsum_congr fun n _ => ?_
  show _ * crraUtility _ (comp _ (basket N j _)) = _
  rw [(basket_ok r j (hp j n).le).2.2, crra_mul (b0.σ_gt_one j) (worth_pos r j) (hp j n)]
  show _ = _ * (W.P.β j ^ n.1 * W.pr n * crraE (W.σ j) (cN (W.house c) (W.r c z) (W.y c z) j (a j) n))
    + _
  rw [crraE_eq (hp j n)]; ring

/-- **A vote equilibrium in spending is one in baskets (PROVED).** -/
theorem basket_eq (hv : W.VoteEq c z a) : BasketEq N W c z a := by
  have hw : ∀ j, 0 < worth N j ^ (1 - W.σ j) := fun j => Real.rpow_pos_of_pos (worth_pos r j) _
  have gd : ∀ {y' : I → IHist S → ℝ} {j n}, GainsB N W c z a j n y' → W.Gains c z a j n y' := by
    rintro y' j n ⟨b, q, h1, h2, η, hη, h3⟩
    obtain ⟨h4, h5⟩ := valB_le r b0 hpr h1
    refine ⟨b, h1.limits, h2, h4, η / worth N j ^ (1 - W.σ j), div_pos hη (hw j), h3.mono fun T hT => ?_⟩
    rw [own_val r b0 hv.pos] at hT
    have h6 := h5 T
    have h7 : worth N j ^ (1 - W.σ j) * (valN (W.at c z (W.y c z)) 0 j (a j) T
        + η / worth N j ^ (1 - W.σ j)) ≤ worth N j ^ (1 - W.σ j) * valN (W.at c z y') 0 j b T := by
      rw [mul_add, mul_div_cancel₀ _ (hw j).ne']; linarith
    exact le_of_mul_le_mul_left h7 (hw j)
  have md : ∀ {y' : I → IHist S → ℝ} {n}, MovesB N W c z a n y' → W.Moves c z a n y' :=
    fun ⟨F, h1, h2⟩ => ⟨F, h1, fun i hi => gd (h2 i hi)⟩
  refine ⟨own_affords r hv.pos hv.limits, fun j b q hq ε hε => ?_,
    fun n τ hτ h => hv.split_unbeaten n τ hτ (md h), fun n θ hθ h => hv.invest_unbeaten n θ hθ (md h)⟩
  obtain ⟨h4, h5⟩ := valB_le r b0 hpr hq
  filter_upwards [hv.best j b hq.limits h4 _ (div_pos hε (hw j))] with T hT
  rw [own_val r b0 hv.pos]
  have h7 := mul_le_mul_of_nonneg_left hT (hw j).le
  rw [mul_add, mul_div_cancel₀ _ (hw j).ne'] at h7
  linarith [h5 T]

omit r hpr [DecidableEq G] [Fintype G] [Fintype S] in
/-- **How far tastes must lean (PROVED).** In a band of capital and capacity there is a
part `s` below one such that spending at every node covers, `s` times, whatever part
of old capital is not carried on. It is found before any goods or tastes are named. -/
theorem lean_part [Nonempty S] (hprod : W.prod = fixedL W.P) (hwork : ∀ j C K, W.work j C K = 0)
    {m0 M cT : ℝ} (hm : 0 < m0) (hcT : 0 < cT) : ∃ s, 0 ≤ s ∧ s < 1 ∧
    ∀ (z : Plan (IHist S)) (a : I → IHist S → ℝ), (∀ n, 0 ≤ W.lam n ∧ W.lam n ≤ lbar) →
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) → (∀ n, cT ≤ z n 1) → (∀ n, z n 2 ∈ Set.Icc W.tlo W.thi) →
      (∀ n, NodeLinks (W.full cT) z a n) → ∀ n, (∀ j, 0 ≤ eats (W.full cT) z a j n) ∧
        (1 - W.P.δ) * kN (W.full cT) plain z n - z n 0 ≤ s * ∑ j, eats (W.full cT) z a j n := by
  have hm' : 0 < min m0 W.P.K0 := lt_min hm b0.reg.K0_pos
  have hc' : 0 < min cT (capTot W.P) := lt_min hcT (capTot_pos b0.reg)
  have hd : 0 < 1 - W.P.δ := by linarith [b0.δ_lt_one]
  set y0 := W.prod.Y (min cT (capTot W.P)) (min m0 W.P.K0)
  have hy0 : 0 < y0 := b0.mreg.Y_pos hc' hm'
  set g0 := (1 - W.topUp) * (W.prod.α - W.thi * lbar) + (W.prod.ω - (1 - W.tlo) * lbar)
  have hg0 : 0 < g0 := add_pos (mul_pos (sub_pos.2 W.topUp_ok.2) (sub_pos.2 b0.cap_ok)) (sub_pos.2 b0.wage_ok)
  set X := max 0 ((1 - W.P.δ) * max M W.P.K0)
  have hX : 0 ≤ X := le_max_left _ _
  have hWX : 0 < g0 * y0 + X := add_pos_of_pos_of_nonneg (mul_pos hg0 hy0) hX
  refine ⟨X / (g0 * y0 + X), div_nonneg hX hWX.le, (div_lt_one hWX).2 (by linarith [mul_pos hg0 hy0]),
    fun z a hl hz0 hz1 hz2 hn n => ?_⟩
  have h := hn n
  have hK : min m0 W.P.K0 ≤ kN (W.full cT) plain z n ∧ kN (W.full cT) plain z n ≤ max M W.P.K0 := by
    unfold kN
    rcases (W.full cT).tr.par n with _ | i
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (hz0 i).1, (hz0 i).2.trans (le_max_left _ _)⟩
  have hC : min cT (capTot W.P) ≤ cap (W.full cT) z n := by
    unfold cap
    rcases (W.full cT).tr.par n with _ | i
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hz1 i)
  have hY : y0 ≤ yN (W.full cT) plain z n := b0.mreg.Y_mono hc' hC hm' hK.1
  have he : ∀ j, eats (W.full cT) z a j n = cons (W.full cT) z a j n := fun j => by
    show _ + W.work j _ _ = _
    rw [hwork, add_zero]
  have he0 : ∀ j, 0 ≤ eats (W.full cT) z a j n := fun j => by rw [he]; exact (h.saving j).2.le
  refine ⟨he0, ?_⟩
  set E := ∑ j, eats (W.full cT) z a j n
  have hE : 0 ≤ E := sum_nonneg fun j _ => he0 j
  set Q := (1 - W.P.δ) * kN (W.full cT) plain z n - z n 0
  have hrn : rnN (W.full cT) plain z n = W.prod.γ * yN (W.full cT) plain z n
      - W.prod.uc * min (W.prod.D (kN (W.full cT) plain z n)) (cap (W.full cT) z n) :=
    b0.mreg.rn_eq h.room h.owned.1
  have hsh : W.prod.α + W.prod.γ + W.prod.ω = 1 := by rw [hprod]; simp only [fixedL]; ring
  have hsum : g0 * y0 + Q ≤ E := by
    have h1 : E + z n 0 + iN (W.full cT) plain z n + W.lam n * yN (W.full cT) plain z n
        + W.prod.uc * min (W.prod.D (kN (W.full cT) plain z n)) (cap (W.full cT) z n)
        = yN (W.full cT) plain z n + (1 - W.P.δ) * kN (W.full cT) plain z n := h.goods
    have h2 : (1 - W.topUp) * (W.prod.α - W.thi * lbar) * yN (W.full cT) plain z n
        ≤ (W.prod.α - z n 2 * W.lam n) * yN (W.full cT) plain z n + (rnN (W.full cT) plain z n - iN (W.full cT) plain z n) :=
      h.keeps b0 (hl n).2 (hl n).1 (hz2 n).2 (hy0.le.trans hY)
    have t1 : z n 2 * W.lam n ≤ W.thi * lbar := mul_le_mul (hz2 n).2 (hl n).2 (hl n).1
      ((b0.tlo_nonneg.trans (hz2 n).1).trans (hz2 n).2)
    have t2 : (1 - z n 2) * W.lam n ≤ (1 - W.tlo) * lbar :=
      mul_le_mul (by linarith [(hz2 n).1]) (hl n).2 (hl n).1 (by linarith [b0.tlo_le, b0.thi_le_one])
    have h3 := mul_le_mul_of_nonneg_right (show W.prod.ω - (1 - W.tlo) * lbar ≤ W.prod.ω - (1 - z n 2) * W.lam n by linarith) (hy0.le.trans hY)
    have h4 : g0 * y0 ≤ g0 * yN (W.full cT) plain z n := mul_le_mul_of_nonneg_left hY hg0.le
    have h5 : W.prod.α = 1 - W.prod.γ - W.prod.ω := by linarith
    simp only [g0] at h4
    have h6 := mul_comm W.prod.α (yN (W.full cT) plain z n)
    have h7 : W.prod.α * yN (W.full cT) plain z n = (1 - W.prod.γ - W.prod.ω) * yN (W.full cT) plain z n := by rw [← h5]
    simp only [Q]
    linarith
  have hQ : Q ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left hK.2 hd.le
    have h2 := (hm.trans_le (hz0 n).1).le
    have h3 : (1 - W.P.δ) * max M W.P.K0 ≤ X := le_max_right _ _
    simp only [Q]; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hWX]
  rcases le_or_gt Q 0 with hq | hq
  · exact (mul_nonpos_of_nonpos_of_nonneg hq hWX.le).trans (mul_nonneg hX hE)
  · have h1 := mul_le_mul_of_nonneg_left hsum hX
    have h2 := mul_le_mul_of_nonneg_right hQ (mul_pos hg0 hy0).le
    nlinarith

end Loop

section Whole

universe u

variable {κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]

/-- **The complete loop with many goods and no last date (PROVED).** Take the core's
conditions, with hours fixed. There is an equilibrium of the core with no last date
and a number `s < 1` such that for ANY productive goods and any tastes that lean
enough (`Mix s`), however unlike the households are:

- at every node, whatever the shocks and whether or not financing is open, every good
  is used up by named uses, every sector adds its value with its own capital, labour
  and compute, no firm of any size makes a profit, and every household has the best
  basket for its tastes;
- every household's plan of claims and baskets catches up with every other it can pay
  for, and both votes stand when gains are counted in baskets.

The prices `price N` are the same at every node. -/
theorem goods_loop {S : Type u} [Fintype S] [DecidableEq S] [Nonempty S] [Nonempty I] [DecidableEq J]
    {D : VData I κ J} {lbar u : ℝ} (b : VoteBase D lbar) (hprod : D.prod = fixedL D.P)
    (hwork : ∀ j C K, D.work j C K = 0)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1)
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ} {k : ℕ}
    (hu : 0 ≤ u) (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s)
    (hP1 : ∀ h, ∑ s, P h s = 1) (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (s m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ), 0 ≤ s ∧ s < 1 ∧ 0 < m0 ∧ 0 < cT ∧
      Complete e x0 f P D u cT z a ∧ (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧
      (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ (G : Type) [Fintype G] [DecidableEq G] (N : Goods G I), GoodsReg N → Mix s N →
        (∀ n, GoodsNode N (voteOn (itree S) ihl e x0 f P D u fun _ => cT) z a n) ∧
        BasketEq N (onTree e x0 f P D u) cT z a := by
  obtain ⟨m0, M, cT, ch, z, a, h1, h2, hc, h3, h4⟩ := complete_no_last_date (k := k) b hj hu hx0 hP
    hP1 hlev hrow
  have hok := onTree_ok (D := D) hu hP hP1 hlev hrow
  obtain ⟨s, s0, s1, hs⟩ := lean_part (W := onTree e x0 f P D u) b hprod hwork h1 h2 (M := M)
  refine ⟨s, m0, M, cT, ch, z, a, s0, s1, h1, h2, hc, h3, h4, fun G _ _ N r hm => ⟨fun n => ?_,
    basket_eq r (W := onTree e x0 f P D u) b hok.pr_pos hc.votes⟩⟩
  obtain ⟨e1, e2⟩ := hs z a (fun n => ⟨hok.lam_nonneg n, hok.lam_le n⟩) h3 (fun n => (h4 n).1)
    hc.votes.split_mem (fun n => (hc.chain n).1) n
  exact goods_node r (V := (onTree e x0 f P D u).full cT) b hprod (hc.chain n).1
    (hok.lam_nonneg n) hm e1 e2

/-- **After a failed repair old capital is not kept up (PROVED).** So there part of it
goes back into its goods, and `Mix` has work to do. -/
theorem closed_shrinks {S : Type u} [Fintype S] {W : VInf S I κ J} {c lbar : ℝ} (b : VoteBase W.toVData lbar)
    {z : Plan (IHist S)} {a : I → IHist S → ℝ} (hv : W.Alloc c z a) {n : IHist S}
    (hn : W.kap n = 0) : z n 0 ≤ (1 - W.P.δ) * kN (W.full c) plain z n := by
  rw [hv.clear n]
  have h1 : ∀ j, a j n ≤ (1 - W.P.δ) * ain (W.house c) j (a j) n := fun j => (hv.limits j n).2 hn
  refine (sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  exact CoreReads.ain_sum b hv.clear n

end Whole

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CoreSectors CompleteLoopVoteTreeWitness

/-- Two goods, each used in making the other. Capital is made of the first, compute of
the second, administration of both. Household `j` spends the part `t j` of what `s`
leaves free on the second good. -/
noncomputable def twoG (s : ℝ) (t : Fin 2 → ℝ) : Goods (Fin 2) (Fin 2) where
  A := !![1 / 5, 1 / 10; 3 / 10, 1 / 5]
  b := ![1 / 2, 7 / 10]
  θ := fun j => ![1 - (1 - s) * t j, (1 - s) * t j]
  cap := ![1, 0]
  chip := ![0, 1]
  run := ![0, 1]
  adm := ![1 / 2, 1 / 2]

theorem twoG_prod (s : ℝ) (t : Fin 2 → ℝ) : Productive (twoG s t).A := by
  refine ⟨fun g h => by fin_cases g <;> fin_cases h <;> norm_num [twoG], fun _ => 1,
    fun _ => one_pos, fun g => ?_⟩
  fin_cases g <;> norm_num [twoG, mulVec, dotProduct, Fin.sum_univ_two]

theorem twoG_price (s : ℝ) (t : Fin 2 → ℝ) : price (twoG s t) = fun _ => 1 := by
  have hp := productive_transpose (twoG_prod s t)
  refine (Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_one_sub hp)) ?_
  show (1 - (twoG s t).Aᵀ) *ᵥ ((1 - (twoG s t).Aᵀ)⁻¹ *ᵥ (twoG s t).b) = _
  rw [one_sub_mulVec_inv hp, sub_mulVec, one_mulVec]
  funext g
  fin_cases g <;> norm_num [twoG, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply]

theorem twoG_reg {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) {t : Fin 2 → ℝ} (ht : ∀ j, 0 ≤ t j ∧ t j ≤ 1) :
    GoodsReg (twoG s t) ∧ Mix s (twoG s t) := by
  have hp := twoG_price s t
  have h2 : ∀ j, 0 ≤ (1 - s) * t j ∧ (1 - s) * t j ≤ 1 - s := fun j =>
    ⟨mul_nonneg (by linarith) (ht j).1, mul_le_of_le_one_right (by linarith) (ht j).2⟩
  refine ⟨
    { prod := twoG_prod s t
      b_pos := fun g => by fin_cases g <;> norm_num [twoG]
      θ_nonneg := fun j g => by
        fin_cases g
        · show 0 ≤ 1 - (1 - s) * t j; linarith [(h2 j).2]
        · exact (h2 j).1
      θ_sum := fun j => by simp [twoG, Fin.sum_univ_two]
      cap_nonneg := fun g => by fin_cases g <;> norm_num [twoG]
      cap_one := by rw [hp]; norm_num [twoG, Fin.sum_univ_two]
      chip_nonneg := fun g => by fin_cases g <;> norm_num [twoG]
      chip_one := by rw [hp]; norm_num [twoG, Fin.sum_univ_two]
      run_nonneg := fun g => by fin_cases g <;> norm_num [twoG]
      run_one := by rw [hp]; norm_num [twoG, Fin.sum_univ_two]
      adm_nonneg := fun g => by fin_cases g <;> norm_num [twoG]
      adm_one := by rw [hp]; norm_num [twoG, Fin.sum_univ_two] }, fun j g => ?_⟩
  rw [hp]
  fin_cases g
  · show s * (1 * 1) ≤ 1 - (1 - s) * t j; linarith [(h2 j).2]
  · show s * (1 * 0) ≤ (1 - s) * t j; linarith [(h2 j).1]

/-- **Witness (PROVED).** Yearly numbers, two households who both own and work, and two
goods that use each other. The first household spends all it can on the second good,
the second only half of that, so they are unlike. A cut comes with chance `1/4` after
every history, and the first one closes financing. Old capital is not kept up there,
and the goods still balance one by one, there and at every other node. -/
theorem goods_witness : ∃ (s cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    0 ≤ s ∧ s < 1 ∧
    Complete shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
      ownD (1 / 10000) cT z a ∧
    GoodsReg (twoG s ![1, 1 / 2]) ∧ Mix s (twoG s ![1, 1 / 2]) ∧
    (twoG s ![1, 1 / 2]).θ 0 ≠ (twoG s ![1, 1 / 2]).θ 1 ∧
    (∀ n, GoodsNode (twoG s ![1, 1 / 2]) (voteOn (itree Bool) ihl shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) fun _ => cT) z a n) ∧
    BasketEq (twoG s ![1, 1 / 2]) (onTree shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)) cT z a ∧
    ¬ FinancingOpen (stateAt shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) [true]) ∧
    ∀ n, ihl n = [true] → z n 0 ≤ (1 - ownD.P.δ) * kN (voteOn (itree Bool) ihl shock
      canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)
      fun _ => cT) plain z n := by
  have hv := canonical_institutional_viability
  have hP : ∀ (h : List Bool) (s : Bool), 0 < cutP h s := fun _ s => by cases s <;> norm_num [cutP]
  obtain ⟨s, m0, M, cT, ch, z, a, s0, s1, -, -, hc, -, -, h⟩ := goods_loop (S := Bool) (e := shock)
    (x0 := canonicalInstitutionalState) (P := cutP) (u := 1 / 10000)
    (f := tightRule canonicalInstitutionalState) (k := 1) ownD_base rfl (fun _ _ _ => rfl)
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
  obtain ⟨r, hm⟩ := twoG_reg s0 s1 (t := ![1, 1 / 2])
    (fun j => by fin_cases j <;> norm_num)
  obtain ⟨g1, g2⟩ := h (Fin 2) _ r hm
  refine ⟨s, cT, z, a, s0, s1, hc, r, hm, fun he => ?_, g1, g2, first_cut_inf, fun n hn => ?_⟩
  · have := congrFun he 1
    change (1 - s) * 1 = (1 - s) * (1 / 2) at this
    linarith
  · refine closed_shrinks (W := onTree shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)) ownD_base hc.votes.toAlloc ?_
    show switchAt _ _ _ (ihl n) = 0
    rw [hn]
    exact ite_eq_right first_cut_inf

end Witness

/-! ## NEGATIVE -/

section Negative

open CoreSectors CompleteLoopVoteTreeWitness CompleteLoopTreeRangeWitness CompleteLoopCapitalRange
open CompleteLoopRepairEquilibrium (year_num)

/-- Output of the yearly economy at its first node is at most 64. The bound is the one
inside `CompleteLoopVoteTreeWitness.year_start`, which does not state it. -/
theorem year_output : outC scarceP (capTot scarceP) 64 ≤ 64 := by
  have hc : capTot scarceP = 1 / 4 := year_start.1
  have hP := scarceP_regular
  refine (min_le_right _ _).trans ?_
  have hb : bse scarceP 64 = 16 * (64 : ℝ) ^ (33 / 100 : ℝ) := by
    unfold bse FirmOptimalComputeDemand.base
    simp [scarceP, ordP, witY]
  have h3 : (64 : ℝ) ^ (33 / 100 : ℝ) ≤ 4 := by
    calc (64 : ℝ) ^ (33 / 100 : ℝ) ≤ (64 : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by
          rw [show (64 : ℝ) = 4 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4 : capTot scarceP ^ scarceP.γ ≤ 1 :=
    Real.rpow_le_one (by rw [hc]; norm_num) (by rw [hc]; norm_num) hP.γ_pos.le
  have h5 : 0 ≤ capTot scarceP ^ scarceP.γ := Real.rpow_nonneg (by rw [hc]; norm_num) _
  rw [hb]
  nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 64 by norm_num) (33 / 100 : ℝ)]

/-- **NEGATIVE: tastes that leave the goods of capital alone (PROVED).** Drop `Mix`.
The yearly economy with 64 units of capital at its first node, the two goods above,
and households that spend everything on the second good. If no capital is carried on,
as at a last date, no gross output serves the plans: old capital turns back into the
first good, nobody eats it, and the sectors can't use that much of it. -/
theorem last_date_NEGATIVE {Nd : Type*} {V : VTree Nd (Fin 2) (Fin 1) (Fin 1)}
    (hV : V.toVData = yearD) {z : Plan Nd} {a : Fin 2 → Nd → ℝ} {n : Nd} (hn : V.tr.par n = none)
    (h : NodeLinks V z a n) (hlam : 0 ≤ V.lam n) (hz : z n 0 = 0) :
    ¬ ∃ x : Fin 2 → ℝ, (∀ g, 0 ≤ x g) ∧
      ∀ g, x g = ∑ h, (twoG 0 ![1, 1]).A g h * x h + finalUse (twoG 0 ![1, 1]) V z a n g := by
  rintro ⟨x, hx, hb⟩
  obtain ⟨D', tr, lam, kap, pr, cl, lq, lab, lo, hi', rl, keep⟩ := V
  obtain rfl : D' = _ := hV
  set V : VTree Nd (Fin 2) (Fin 1) (Fin 1) :=
    ⟨yearD, tr, lam, kap, pr, cl, lq, lab, lo, hi', rl, keep⟩ with hVd
  have hK : kN V plain z n = 64 := by unfold kN; rw [hn]; exact year_num.2
  have hδ : V.P.δ = 2 / 25 := by show yearD.P.δ = _; norm_num [yearD, scarceP, ordP]
  have hY0 : 0 < yN V plain z n := yearD_base.mreg.Y_pos h.room h.owned.1
  have hY : yN V plain z n ≤ 64 := by
    have hc : cap V z n = capTot scarceP := by unfold cap; rw [hn]; rfl
    have h1 : yN V plain z n = outC scarceP (capTot scarceP) 64 := by unfold yN; rw [hc, hK]; rfl
    rw [h1]
    exact year_output
  have hu : 0 ≤ V.prod.uc * min (V.prod.D (kN V plain z n)) (cap V z n) :=
    (mul_pos yearD_base.mreg.uc_pos (lt_min (yearD_base.mreg.D_pos h.owned.1) h.room)).le
  have hi := h.capacity.1
  have hg := h.goods
  have hl : 0 ≤ V.lam n * yN V plain z n := mul_nonneg hlam hY0.le
  have hl1 : V.lam n * yN V plain z n ≤ yN V plain z n := by
    have c1 : 0 < yearD.prod.α - z n 2 * V.lam n := h.covers.1
    have c2 : 0 < yearD.prod.ω - (1 - z n 2) * V.lam n := pos_of_mul_pos_left h.covers.2 hY0.le
    have c3 : yearD.prod.α + yearD.prod.ω ≤ 1 := by norm_num [yearD, fixedL, scarceP, ordP]
    exact mul_le_of_le_one_left hY0.le (by linarith)
  have hE : ∀ j, 0 ≤ eats V z a j n := fun j => by
    show 0 ≤ _ + (0 : ℝ)
    rw [add_zero]; exact (h.saving j).2.le
  have hE0 := hE 0
  have hE1 := hE 1
  have hp := twoG_price 0 ![1, 1]
  have e0 : ∀ j e, basket (twoG 0 ![1, 1]) j e 0 = 0 := fun j e => by
    unfold basket; rw [hp]; fin_cases j <;> simp [twoG]
  have e1 : ∀ j e, basket (twoG 0 ![1, 1]) j e 1 = e := fun j e => by
    unfold basket; rw [hp]; fin_cases j <;> simp [twoG]
  have h0 := hb 0
  have h1 := hb 1
  unfold finalUse at h0 h1
  simp only [e0, e1, hz, hK, hδ, Fin.sum_univ_two, used] at h0 h1
  rw [hz, hK, hδ] at hg
  rw [hK] at hu
  norm_num [twoG, Fin.sum_univ_two] at h0 h1 hg
  linarith [hx 0, hx 1]

end Negative

end CoreGoods

#print axioms CoreGoods.price_eq
#print axioms CoreGoods.gross_ok
#print axioms CoreGoods.basket_best
#print axioms CoreGoods.goods_node
#print axioms CoreGoods.valB_le
#print axioms CoreGoods.basket_eq
#print axioms CoreGoods.lean_part
#print axioms CoreGoods.goods_loop
#print axioms CoreGoods.closed_shrinks
#print axioms CoreGoods.goods_witness
#print axioms CoreGoods.last_date_NEGATIVE
