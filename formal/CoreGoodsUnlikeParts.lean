/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods
import CoreSectors
import CoreGoodsLikeParts

/-!
# Unlike parts and unlike baskets at node prices: the loop piece, and where it stops

`CoreGoodsLikeParts` states the exact condition (`LikeParts`, the same mix of
capital, labour and compute in every sector) under which the sector price list
does not move, and shows proportional worth-one baskets in `CoreGoods` collapse
to one basket. This file takes the other side, which `CoreGoods` records as
OPEN ("Unlike parts AND unlike baskets together are OPEN"): sectors with unlike
parts, baskets that are unlike, and a price list that is allowed to depend on
the node's capital, labour and compute. It proves what that combination does
to basket worths and to the lean (`Mix`) bound, assembles the sector conclusions
that hold at every node, and states plainly what is still missing for a loop.

Status: PARTIAL. The node piece and the worth movement are proved; the loop
join across nodes is OPEN, as stated under Limits below.

## Definitions

- `UnlikeParts N`: not `CoreGoodsLikeParts.LikeParts N`.
- `UnlikeBaskets Q`: not `CoreGoodsLikeParts.LikeBaskets Q` (the compute,
  running-compute and administration baskets are not all proportional to the
  basket of capital).
- `nodePrice N K L C g`: the sector price of good `g` when the economy has
  capital `K`, labour `L` and compute `C`, in units of the final good. This is
  the price list of `CoreGoodsLikeParts.price_fixed_of_likeParts` and of
  `CoreSectors.price_moves`, named so a node can carry its own list.
- `worthOf p x`: what the fixed physical basket `x` is worth at prices `p`,
  `∑ g, p g * x g`. In `CoreGoods.GoodsReg` the four baskets are worth one at
  the one fixed list `CoreGoods.price Q`; here the list may move.
- `MixAt p s Q`: the `CoreGoods.Mix` lean bound stated at prices `p` instead
  of at `CoreGoods.price Q`.
- `NodePiece N K L C`: what the sectors give at one node — positive prices, no
  firm of any size in any sector making a profit with the sectors' own inputs
  breaking even, and no nonnegative bundle worth more than it costs at node
  prices, with the final-good bundle breaking even. Every field is an existing `CoreSectors` theorem
  applied by name (`node_loop_piece`); nothing is assumed.

## PROVED

- `unlikeParts_iff_not_sameMix`, `unlikeParts_exists_sector`: unlike parts is
  exactly not the same allocation mix, so some sector holds a part of capital
  different from its part of labour or from its part of compute. This is
  `CoreGoodsLikeParts.likeParts_iff_sameMix` negated, nothing more.
- `worthOf_const_of_likeParts`, `mixAt_const_of_likeParts`: under like parts,
  every fixed basket is worth the same at every positive `(K, L, C)` as at
  `(1, 1, 1)`, and the lean bound at node prices is the lean bound at
  `(1, 1, 1)`. This is `price_fixed_of_likeParts` summed over the basket.
- `node_loop_piece`, `unlike_loop_nodes`: at every node, whatever the parts,
  `NodePiece` holds — `CoreSectors.no_sector_profit` and
  `CoreSectors.final_costs` at that node's stocks, with positive node prices.
  Unlike parts do not break the sector conclusions node by node; what they
  break is carrying one price list, and one set of basket worths, across nodes.
- `worthOf_twoN_eq`, `worthOf_twoN_strictAnti`, `worthOf_twoN_const_of_zero`:
  in `CoreSectors.twoN` a fixed basket `x` is worth `x 0 + nodePrice .. 1 * x 1`
  (good `0` is the numéraire, `nodePrice_twoN_zero`), so its worth strictly
  falls from capital `1` to capital `2` if it contains any of good `1`, and is
  unchanged if it contains none (`CoreSectors.price_moves` moves the price).
- `worth_one_both_nodes_NEGATIVE`: a fixed basket containing good `1` cannot be
  worth one at both capitals. So the worth-one conditions of `GoodsReg`
  (`cap_one`, `chip_one`, `run_one`, `adm_one`) cannot all be carried across
  nodes at sector prices by fixed physical baskets when the parts are unlike:
  a basket with a positive amount of good `1` does not keep its worth.
- `lean_bound_loosens_twoN`: the lean bound `s * (p 1 * x 1)` for a basket
  containing good `1` is strictly smaller at capital `2` than at capital `1`
  (for `s > 0`). A `Mix`-style condition checked at one node's prices is a
  different condition at another node; neither direction is proved here.
- `unlike_loop_witness`: two nodes (capital `1` and `2`, labour and compute
  `1`), `twoN` with unlike parts
  (`CoreGoodsLikeParts.twoN_not_likeParts`) and
  `CoreGoods.twoG (1 / 2) ![1, 1 / 2]` with unlike baskets
  (`CoreGoodsLikeParts.twoG_not_likeBaskets_NEGATIVE`), meeting `GoodsReg` and
  `Mix (1 / 2)` at its fixed prices. At node prices the capital basket
  `![1, 0]` is worth one at both nodes, while the compute, running-compute and
  administration baskets are each worth strictly less at the second node, and
  the compute basket cannot be worth one at both. `NodePiece` holds at both
  nodes. Unlike baskets do not move together: their worths move by their
  unlike contents.

## Limits (PARTIAL / OPEN)

- This is not a loop. No theorem here puts node prices inside
  `CoreGoods.GoodsNode` or `CoreGoods.BasketEq`, balances goods good by good at
  node prices (the `finalUse` / `gross_ok` accounting at a moving list), makes
  the core's one utility equal a composite whose worth moves by node, or
  derives the next node's stocks from this node's baskets. `unlike_loop_nodes`
  is the sector conclusion at each node separately; the join to claims,
  votes and household baskets across nodes is OPEN, as in `CoreGoods`.
- Basket worths moving is proved, and worth-one at two nodes is refuted for
  baskets containing good `1`; what replaces worth-one is not chosen here.
  Renormalising the baskets node by node would make the physical basket of
  capital itself move, and then `Mix`, the capital stock account and the
  claims on it all have to be restated. That choice, and its consequences,
  are OPEN.
- `MixAt` is stated and its bound is shown to move; no sufficiency theorem
  (the `CoreGoods.final_nonneg` / `goods_node` role of `Mix`) is proved at
  node prices. Whether a node-by-node lean bound is enough for goods to
  balance when old capital is not kept up is OPEN.
- Unlike parts in general are not shown to move any price:
  `unlikeParts_exists_sector` gives a sector holding unlike parts of capital
  and labour or compute, and `twoN` gives one network whose price and basket
  worths move. That every unlike network has a moving price, or a moving
  basket worth, is OPEN (the same necessity gap recorded in
  `CoreGoodsLikeParts`).
- The two technologies are not joined: sector goods inputs are Cobb-Douglas
  (`CoreSectors.mk`, parts `M g h`) while `CoreGoods` goods inputs are fixed
  amounts (`Q.A`) with fixed value added (`Q.b`). Nothing here identifies
  `Q.A` / `Q.b` with the sectors' inputs at a node, so `CoreGoods.price_eq`
  at node prices is not claimed.
- Labour has no basket field in `CoreGoods.Goods`, tastes are Cobb-Douglas,
  and hours are fixed, as in the files reused.

## Reuse audit (names read in the worktree copies and the like-parts draft)

- `CoreGoodsLikeParts`: `LikeParts`, `SameMix`, `LikeBaskets`,
  `likeParts_iff_sameMix`, `price_fixed_of_likeParts`, `twoN_not_likeParts`,
  `twoG_not_likeBaskets_NEGATIVE`.
- `CoreSectors`: `Net`, `NetReg`, `lam`, `sα`, `sω`, `sγ`, `pK`, `pL`, `pC`,
  `mk`, `gross`, `toFinal`, `inter`, `lvl`, `price`, `final_gross`,
  `no_sector_profit`, `final_costs`, `gross_pos`, `twoN`, `twoN_reg`,
  `twoN_lam`, `twoN_pos`, `price_moves`.
- `CoreGoods`: `Goods`, `GoodsReg`, `Mix`, `twoG`, `twoG_reg`.
- `CoreFirms.final`, `CoreFirms.make`.
-/

namespace CoreGoodsUnlikeParts

open Finset

variable {G I : Type*} [Fintype G] [DecidableEq G]

/-! ## The unlike side -/

/-- **Unlike parts.** Capital, labour and compute are not in the same mix in
every sector. -/
def UnlikeParts (N : CoreSectors.Net G) : Prop :=
  ¬ CoreGoodsLikeParts.LikeParts N

/-- **Unlike baskets.** The compute, running-compute and administration baskets
are not all proportional to the basket of capital. -/
def UnlikeBaskets (Q : CoreGoods.Goods G I) : Prop :=
  ¬ CoreGoodsLikeParts.LikeBaskets Q

/-- **The price list at a node.** Sector prices when the economy has capital
`K`, labour `L` and compute `C`, in units of the final good. -/
noncomputable def nodePrice (N : CoreSectors.Net G) (K L C : ℝ) (g : G) : ℝ :=
  CoreSectors.price N
    (CoreFirms.final N.θ (CoreSectors.toFinal N K L C)) K L C g

/-- **What a fixed basket is worth at prices `p`.** -/
noncomputable def worthOf (p x : G → ℝ) : ℝ := ∑ g, p g * x g

/-- **The lean bound at prices `p`.** `CoreGoods.Mix` with `CoreGoods.price Q`
replaced by `p`: every household spends at least the part `s` of what each good
is worth in the basket of capital, at these prices. -/
def MixAt (p : G → ℝ) (s : ℝ) (Q : CoreGoods.Goods G I) : Prop :=
  ∀ j g, s * (p g * Q.cap g) ≤ Q.θ j g

section Unlike

variable {N : CoreSectors.Net G} (r : CoreSectors.NetReg N)
  (hl : ∀ g, 0 < CoreSectors.lam N g)

/-- **Unlike parts are exactly not the same mix (PROVED).**
`CoreGoodsLikeParts.likeParts_iff_sameMix`, negated. -/
theorem unlikeParts_iff_not_sameMix [Nonempty G] :
    UnlikeParts N ↔ ¬ CoreGoodsLikeParts.SameMix N :=
  not_congr (CoreGoodsLikeParts.likeParts_iff_sameMix r hl)

/-- **Some sector holds unlike parts (PROVED).** With unlike parts, some sector
holds a part of capital different from its part of labour, or from its part of
compute. No price movement is claimed from this alone. -/
theorem unlikeParts_exists_sector [Nonempty G] (h : UnlikeParts N) :
    ∃ h, CoreSectors.pK N h ≠ CoreSectors.pL N h
      ∨ CoreSectors.pK N h ≠ CoreSectors.pC N h := by
  by_contra hn
  push_neg at hn
  exact h ((CoreGoodsLikeParts.likeParts_iff_sameMix r hl).mpr
    fun h => ⟨(hn h).1, (hn h).2⟩)

/-- **Node prices are positive (PROVED).** Final output is positive by
`CoreSectors.final_gross`, and each price is a positive share of it over
positive gross output. -/
theorem nodePrice_pos [Nonempty G] {K L C : ℝ} (hK : 0 < K) (hL : 0 < L)
    (hC : 0 < C) (g : G) : 0 < nodePrice N K L C g := by
  have hY : 0 < CoreFirms.final N.θ (CoreSectors.toFinal N K L C) := by
    rw [CoreSectors.final_gross r hl hK hL hC]
    unfold CoreFirms.make
    exact mul_pos (Real.exp_pos _)
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hK _)
        (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hC _))
  unfold nodePrice CoreSectors.price
  exact div_pos (mul_pos (hl g) hY) (CoreSectors.gross_pos N K L C g)

/-- **Under like parts every basket keeps its worth (PROVED).** The contrast
case: with like parts a fixed physical basket is worth the same at every
positive `(K, L, C)` as at `(1, 1, 1)`, by
`CoreGoodsLikeParts.price_fixed_of_likeParts` summed over the basket. -/
theorem worthOf_const_of_likeParts [Nonempty G]
    (hlike : CoreGoodsLikeParts.LikeParts N)
    {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) (x : G → ℝ) :
    worthOf (nodePrice N K L C) x = worthOf (nodePrice N 1 1 1) x := by
  unfold worthOf nodePrice
  exact sum_congr rfl fun g _ => by
    rw [CoreGoodsLikeParts.price_fixed_of_likeParts r hl hlike hK hL hC g]

/-- **Under like parts the lean bound does not move (PROVED).** `MixAt` at node
prices is `MixAt` at `(1, 1, 1)`. -/
theorem mixAt_const_of_likeParts [Nonempty G]
    (hlike : CoreGoodsLikeParts.LikeParts N)
    {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    (s : ℝ) (Q : CoreGoods.Goods G I) :
    MixAt (nodePrice N K L C) s Q ↔ MixAt (nodePrice N 1 1 1) s Q := by
  have hp : nodePrice N K L C = nodePrice N 1 1 1 := funext fun g =>
    CoreGoodsLikeParts.price_fixed_of_likeParts r hl hlike hK hL hC g
  rw [hp]

end Unlike

/-! ## What the sectors give at a node, whatever the parts -/

/-- **The sector conclusions at one node.** Positive prices; no firm of any
size in any sector makes a profit at node prices, with the sectors' own inputs
breaking even; and no final bundle is worth more than it costs at node prices,
with the final bundle itself breaking even. -/
def NodePiece (N : CoreSectors.Net G) (K L C : ℝ) : Prop :=
  (∀ g, 0 < nodePrice N K L C g)
    ∧ (∀ h, (∀ (k l c : ℝ) (z : G → ℝ), 0 ≤ k → 0 ≤ l → 0 ≤ c →
          (∀ g, 0 ≤ z g) →
          nodePrice N K L C h * CoreSectors.mk N h k l c z
            ≤ CoreSectors.sα N
                * CoreFirms.final N.θ (CoreSectors.toFinal N K L C) / K * k
              + CoreSectors.sω N
                * CoreFirms.final N.θ (CoreSectors.toFinal N K L C) / L * l
              + CoreSectors.sγ N
                * CoreFirms.final N.θ (CoreSectors.toFinal N K L C) / C * c
              + ∑ g, nodePrice N K L C g * z g)
        ∧ nodePrice N K L C h * CoreSectors.gross N K L C h
            = CoreSectors.sα N
                * CoreFirms.final N.θ (CoreSectors.toFinal N K L C) / K
                * (CoreSectors.pK N h * K)
              + CoreSectors.sω N
                * CoreFirms.final N.θ (CoreSectors.toFinal N K L C) / L
                * (CoreSectors.pL N h * L)
              + CoreSectors.sγ N
                * CoreFirms.final N.θ (CoreSectors.toFinal N K L C) / C
                * (CoreSectors.pC N h * C)
              + ∑ g, nodePrice N K L C g * CoreSectors.inter N K L C g h)
    ∧ (∀ y : G → ℝ, (∀ g, 0 ≤ y g) →
          CoreFirms.final N.θ y ≤ ∑ g, nodePrice N K L C g * y g)
    ∧ ∑ g, nodePrice N K L C g * CoreSectors.toFinal N K L C g
        = CoreFirms.final N.θ (CoreSectors.toFinal N K L C)

/-- **The sector piece at every node (PROVED).** `CoreSectors.no_sector_profit`
and `CoreSectors.final_costs` at the node's stocks. Unlike parts do not break
this; they break carrying one price list across nodes. -/
theorem node_loop_piece {N : CoreSectors.Net G} (r : CoreSectors.NetReg N)
    (hl : ∀ g, 0 < CoreSectors.lam N g) [Nonempty G]
    {K L C : ℝ} (hK : 0 < K) (hL : 0 < L) (hC : 0 < C) :
    NodePiece N K L C := by
  have hY : 0 < CoreFirms.final N.θ (CoreSectors.toFinal N K L C) := by
    rw [CoreSectors.final_gross r hl hK hL hC]
    unfold CoreFirms.make
    exact mul_pos (Real.exp_pos _)
      (mul_pos (mul_pos (Real.rpow_pos_of_pos hK _)
        (Real.rpow_pos_of_pos hL _)) (Real.rpow_pos_of_pos hC _))
  refine ⟨fun g => nodePrice_pos r hl hK hL hC g,
    fun h => CoreSectors.no_sector_profit r hl hY hK hL hC h,
    (CoreSectors.final_costs r hl K L C).1,
    (CoreSectors.final_costs r hl K L C).2⟩

/-- **Node by node (PROVED).** With stocks `K n`, `L n`, `C n` at each node,
the sector piece holds at every node. This is not yet a loop: nothing here
derives one node's stocks from another node's baskets, balances goods at node
prices, or joins claims and household baskets across nodes (OPEN). -/
theorem unlike_loop_nodes {Nd : Type*} {N : CoreSectors.Net G}
    (r : CoreSectors.NetReg N) (hl : ∀ g, 0 < CoreSectors.lam N g)
    [Nonempty G] {K L C : Nd → ℝ}
    (hK : ∀ n, 0 < K n) (hL : ∀ n, 0 < L n) (hC : ∀ n, 0 < C n) (n : Nd) :
    NodePiece N (K n) (L n) (C n) :=
  node_loop_piece r hl (hK n) (hL n) (hC n)

/-! ## Basket worths in `twoN`: unlike baskets move by their contents -/

/-- Final output of `twoN` is gross output of good `0`, the only good in the
final good. -/
theorem final_twoN (K L C : ℝ) :
    CoreFirms.final CoreSectors.twoN.θ (CoreSectors.toFinal CoreSectors.twoN K L C)
      = CoreSectors.gross CoreSectors.twoN K L C 0 := by
  unfold CoreFirms.final CoreSectors.toFinal
  rw [Fin.prod_univ_two, CoreSectors.twoN_lam]
  simp [CoreSectors.twoN]

/-- **Good `0` is the numéraire (PROVED).** Its node price is `1` at every
capital, labour and compute. -/
theorem nodePrice_twoN_zero (K L C : ℝ) :
    nodePrice CoreSectors.twoN K L C 0 = 1 := by
  unfold nodePrice CoreSectors.price
  rw [final_twoN, CoreSectors.twoN_lam]
  simp [div_self (CoreSectors.gross_pos CoreSectors.twoN K L C 0).ne']

/-- **Good `1` is strictly cheaper at capital `2` (PROVED).**
`CoreSectors.price_moves` at `K = 1`, `K' = 2`, `L = C = 1`, under the name
`nodePrice`. -/
theorem nodePrice_twoN_one_lt :
    nodePrice CoreSectors.twoN 2 1 1 1 < nodePrice CoreSectors.twoN 1 1 1 1 :=
  CoreSectors.price_moves one_pos (by norm_num) one_pos one_pos

/-- **A basket's worth in `twoN` (PROVED).** Worth is the content of good `0`
plus the node price of good `1` times the content of good `1`. -/
theorem worthOf_twoN_eq (K L C : ℝ) (x : Fin 2 → ℝ) :
    worthOf (nodePrice CoreSectors.twoN K L C) x
      = x 0 + nodePrice CoreSectors.twoN K L C 1 * x 1 := by
  unfold worthOf
  rw [Fin.sum_univ_two, nodePrice_twoN_zero]
  ring

/-- **A basket containing good `1` loses worth as capital grows (PROVED).**
From capital `1` to capital `2` its worth strictly falls, by exactly its
content of good `1` times that good's price fall. -/
theorem worthOf_twoN_strictAnti {x : Fin 2 → ℝ} (hx : 0 < x 1) :
    worthOf (nodePrice CoreSectors.twoN 2 1 1) x
      < worthOf (nodePrice CoreSectors.twoN 1 1 1) x := by
  rw [worthOf_twoN_eq, worthOf_twoN_eq]
  have h := mul_lt_mul_of_pos_right nodePrice_twoN_one_lt hx
  linarith

/-- **A basket with no good `1` keeps its worth (PROVED).** Its worth is its
content of the numéraire good at both capitals. -/
theorem worthOf_twoN_const_of_zero {x : Fin 2 → ℝ} (hx : x 1 = 0) :
    worthOf (nodePrice CoreSectors.twoN 2 1 1) x
      = worthOf (nodePrice CoreSectors.twoN 1 1 1) x := by
  rw [worthOf_twoN_eq, worthOf_twoN_eq, hx]
  ring

/-- **NEGATIVE: worth one cannot be carried across both nodes (PROVED).** A
fixed basket containing good `1` is not worth one at capital `1` and at
capital `2`. The worth-one conditions of `CoreGoods.GoodsReg` therefore cannot
all hold at node prices across nodes for fixed physical baskets. A basket
with no good `1` in it does keep its worth (`worthOf_twoN_const_of_zero`). -/
theorem worth_one_both_nodes_NEGATIVE {x : Fin 2 → ℝ} (hx : 0 < x 1) :
    ¬ (worthOf (nodePrice CoreSectors.twoN 1 1 1) x = 1
      ∧ worthOf (nodePrice CoreSectors.twoN 2 1 1) x = 1) := by
  rintro ⟨h1, h2⟩
  have h := worthOf_twoN_strictAnti hx
  linarith

/-- **The lean bound loosens for baskets containing good `1` (PROVED).** For
`s > 0`, the bound `s * (p 1 * x 1)` that a `Mix`-style condition puts on
tastes for good `1` is strictly smaller at capital `2` than at capital `1`.
A lean condition checked at one node's prices is a different condition at the
other node. -/
theorem lean_bound_loosens_twoN {s : ℝ} (hs : 0 < s) {x : Fin 2 → ℝ}
    (hx : 0 < x 1) :
    s * (nodePrice CoreSectors.twoN 2 1 1 1 * x 1)
      < s * (nodePrice CoreSectors.twoN 1 1 1 1 * x 1) := by
  have h := mul_lt_mul_of_pos_right nodePrice_twoN_one_lt hx
  exact mul_lt_mul_of_pos_left h hs

/-! ## Witness: unlike parts, unlike baskets, two nodes -/

/-- **Witness (PROVED).** Two nodes, capital `1` then `2`, labour and compute
`1`. The sectors `twoN` have unlike parts and the goods
`twoG (1 / 2) ![1, 1 / 2]` have unlike baskets, meeting `GoodsReg` and
`Mix (1 / 2)` at their fixed prices. At node prices the capital basket
`![1, 0]` is worth one at both nodes, while the compute, running-compute and
administration baskets are each worth strictly less at the second node, the
compute basket cannot be worth one at both nodes, and the sector piece
(`NodePiece`) holds at both nodes. Unlike baskets' worths move by their unlike
contents; no one list of basket worths serves both nodes. -/
theorem unlike_loop_witness :
    UnlikeParts CoreSectors.twoN
      ∧ UnlikeBaskets (CoreGoods.twoG (1 / 2) ![1, 1 / 2])
      ∧ CoreGoods.GoodsReg (CoreGoods.twoG (1 / 2) ![1, 1 / 2])
      ∧ CoreGoods.Mix (1 / 2) (CoreGoods.twoG (1 / 2) ![1, 1 / 2])
      ∧ worthOf (nodePrice CoreSectors.twoN 1 1 1)
          (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).cap = 1
      ∧ worthOf (nodePrice CoreSectors.twoN 2 1 1)
          (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).cap = 1
      ∧ worthOf (nodePrice CoreSectors.twoN 2 1 1)
            (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).chip
          < worthOf (nodePrice CoreSectors.twoN 1 1 1)
            (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).chip
      ∧ worthOf (nodePrice CoreSectors.twoN 2 1 1)
            (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).run
          < worthOf (nodePrice CoreSectors.twoN 1 1 1)
            (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).run
      ∧ worthOf (nodePrice CoreSectors.twoN 2 1 1)
            (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).adm
          < worthOf (nodePrice CoreSectors.twoN 1 1 1)
            (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).adm
      ∧ ¬ (worthOf (nodePrice CoreSectors.twoN 1 1 1)
              (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).chip = 1
            ∧ worthOf (nodePrice CoreSectors.twoN 2 1 1)
              (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).chip = 1)
      ∧ NodePiece CoreSectors.twoN 1 1 1
      ∧ NodePiece CoreSectors.twoN 2 1 1 := by
  obtain ⟨r, hm, hnot⟩ :=
    CoreGoodsLikeParts.twoG_not_likeBaskets_NEGATIVE
  have hchip : 0 < (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).chip 1 := by
    norm_num [CoreGoods.twoG]
  have hrun : 0 < (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).run 1 := by
    norm_num [CoreGoods.twoG]
  have hadm : 0 < (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).adm 1 := by
    norm_num [CoreGoods.twoG]
  have hcap : ∀ K : ℝ, worthOf (nodePrice CoreSectors.twoN K 1 1)
      (CoreGoods.twoG (1 / 2) ![1, 1 / 2]).cap = 1 := by
    intro K
    rw [worthOf_twoN_eq]
    norm_num [CoreGoods.twoG]
  exact ⟨CoreGoodsLikeParts.twoN_not_likeParts, hnot, r, hm,
    hcap 1, hcap 2,
    worthOf_twoN_strictAnti hchip,
    worthOf_twoN_strictAnti hrun,
    worthOf_twoN_strictAnti hadm,
    worth_one_both_nodes_NEGATIVE hchip,
    node_loop_piece CoreSectors.twoN_reg CoreSectors.twoN_pos
      one_pos one_pos one_pos,
    node_loop_piece CoreSectors.twoN_reg CoreSectors.twoN_pos
      (by norm_num) one_pos one_pos⟩

end CoreGoodsUnlikeParts

#print axioms CoreGoodsUnlikeParts.unlikeParts_iff_not_sameMix
#print axioms CoreGoodsUnlikeParts.unlikeParts_exists_sector
#print axioms CoreGoodsUnlikeParts.nodePrice_pos
#print axioms CoreGoodsUnlikeParts.worthOf_const_of_likeParts
#print axioms CoreGoodsUnlikeParts.mixAt_const_of_likeParts
#print axioms CoreGoodsUnlikeParts.node_loop_piece
#print axioms CoreGoodsUnlikeParts.unlike_loop_nodes
#print axioms CoreGoodsUnlikeParts.worthOf_twoN_strictAnti
#print axioms CoreGoodsUnlikeParts.worth_one_both_nodes_NEGATIVE
#print axioms CoreGoodsUnlikeParts.lean_bound_loosens_twoN
#print axioms CoreGoodsUnlikeParts.unlike_loop_witness
#print axioms CoreGoodsUnlikeParts.final_twoN
#print axioms CoreGoodsUnlikeParts.nodePrice_twoN_zero
#print axioms CoreGoodsUnlikeParts.nodePrice_twoN_one_lt
#print axioms CoreGoodsUnlikeParts.worthOf_twoN_eq
#print axioms CoreGoodsUnlikeParts.worthOf_twoN_const_of_zero
