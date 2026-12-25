/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoodsUnlikeParts
import CoreGoodsMendRoutesBC

/-!
# Unlike parts and unlike baskets in one loop, with mend routes B and C:
# the conditional node join, and where the loop still stops (OPEN)

Status: PARTIAL. The conditional node join below is proved from the named
theorems of `CoreGoodsUnlikeParts` (which imports `CoreGoodsLikeParts`) and
`CoreGoodsMendRoutesBC` (which imports `CoreGoodsMend`); the loop across
nodes is OPEN, as stated under Limits below.

## What is assembled here (conditional, as stated)

- `UnlikeJoinNode`: one node carrying, at the same time, unlike sector parts
  (`CoreGoodsUnlikeParts.UnlikeParts N`), unlike baskets
  (`CoreGoodsUnlikeParts.UnlikeBaskets Q`), the sector conclusions at that
  node's stocks (`CoreGoodsUnlikeParts.NodePiece N K L C`, at node prices
  `CoreGoodsUnlikeParts.nodePrice N K L C`), route B accounting (mending paid
  from eating: gross balance and value added with
  `CoreGoodsMendRoutesBC.eatCut` giving way and
  `CoreGoodsMend.mendPhys` named as receiver, the cut worth exactly the
  mending, borne cuts adding up), and route C accounting (damage good
  delivered: gross balance and value added with
  `CoreGoodsMendRoutesBC.admDamage` giving way and
  `CoreGoodsMendRoutesBC.hitPhys` named as receiver, the delivered good and
  the administration part removed each worth exactly the loss).
  `unlikeJoinNode_of_node` assembles it from
  `CoreGoodsUnlikeParts.node_loop_piece`,
  `CoreGoodsMendRoutesBC.mend_from_eating`,
  `CoreGoodsMendRoutesBC.eatCut_borne_sum`,
  `CoreGoodsMendRoutesBC.hit_delivered` and
  `CoreGoodsMendRoutesBC.admDamage_value`, applied by name. Nothing is
  reproved and nothing new is assumed beyond the hypotheses those theorems
  already carry (`GoodsNode`, nonnegativity of the two new final uses `hdB'`
  and `hdC'`, nonzero output and total eating, positive stocks).
- `unlikeJoin_nodes`: the sector piece at every node beside unlike parts and
  unlike baskets, from `CoreGoodsUnlikeParts.unlike_loop_nodes`. Node by
  node only: no node's stocks are derived from another node's baskets.
- `unlikeJoin_witness`: the two-node witness of
  `CoreGoodsUnlikeParts.unlike_loop_witness` repackaged — `CoreSectors.twoN`
  with unlike parts, `CoreGoods.twoG (1 / 2) ![1, 1 / 2]` with unlike
  baskets meeting `GoodsReg` and `Mix (1 / 2)` at its fixed prices, capital
  basket worth one at both nodes' sector prices, compute / running-compute /
  administration baskets each worth strictly less at capital `2`, and
  `NodePiece` at both nodes.
- `lean_bound_loosens_join`: the lean bound for a basket containing good `1`
  is strictly smaller at capital `2` than at capital `1`
  (`CoreGoodsUnlikeParts.lean_bound_loosens_twoN`), so a `MixAt` condition
  checked at one node's prices is a different condition at another node.

## NEGATIVE

- `worth_one_both_nodes_join_NEGATIVE`
  (`CoreGoodsUnlikeParts.worth_one_both_nodes_NEGATIVE`): a fixed basket
  containing good `1` cannot be worth one at both capitals. The worth-one
  conditions of `GoodsReg` (`cap_one`, `chip_one`, `run_one`, `adm_one`)
  cannot all be carried across nodes at sector prices by fixed physical
  baskets when the parts are unlike. This is the exact obstruction to
  putting node prices inside `GoodsNode` / `BasketEq` unchanged.
- `no_fixed_price_bridge_twoN_NEGATIVE`: no goods system `Q` on `Fin 2` has
  its one fixed list `CoreGoods.price Q` equal to the sector list
  `nodePrice CoreSectors.twoN K L C` at every `(K, L, C)`. This is
  `CoreGoodsUnlikeParts.nodePrice_twoN_one_lt` (itself
  `CoreSectors.price_moves`) against the identification, stated for the
  joined objects. The price field of any goods–sectors bridge is false as
  stated for unlike parts; it needs `CoreGoodsLikeParts.LikeParts`
  (`CoreGoodsLikeParts.price_fixed_of_likeParts`,
  `CoreGoodsUnlikeParts.worthOf_const_of_likeParts`,
  `CoreGoodsUnlikeParts.mixAt_const_of_likeParts` give the like-parts
  contrast) or genuinely node-dependent prices in `Goods` / `BasketEq`,
  which then moves the core's one utility by node. OPEN which.
- `routeB_old_spending_join_NEGATIVE`
  (`CoreGoodsMendRoutesBC.reduced_basket_not_best_NEGATIVE`): drop the fall
  in eating and the route B reduced basket is strictly worse at the old
  spending. Route B is not an equilibrium at the old `(z, a)`; the new
  equilibrium at reduced eating is OPEN (below).
- `routeC_on_top_join_NEGATIVE`
  (`CoreGoodsMendRoutesBC.hit_on_top_NEGATIVE`): drop the removal of the
  administration part and the delivered damage good on top raises value
  added past output. Some named use must give way on route C too.
- `routeB_share_gt_one_join_NEGATIVE`
  (`CoreGoodsMendRoutesBC.mendCutShare_gt_one_NEGATIVE`): if the mending
  costs more than total eating, the route B share exceeds one and remaining
  spending is negative. Nothing in the loop yet bounds mending cost by
  total eating.

## Limits (PARTIAL / OPEN) — this is not yet one loop

- **Two price lists stand side by side, unidentified.** `NodePiece` is at
  sector node prices `nodePrice N K L C`; routes B and C are accounting at
  the goods' one fixed list `CoreGoods.price Q`
  (`CoreGoodsMendRoutesBC.eatCut_value`, `hitPhys_value` are worths at
  `CoreGoods.price Q`). `UnlikeJoinNode` joins them at one node as a
  conjunction; it does not identify the lists, and
  `no_fixed_price_bridge_twoN_NEGATIVE` shows the identification is false
  for `twoN` across capitals. Putting `nodePrice` inside
  `CoreGoods.GoodsNode` / `CoreGoods.BasketEq`, balancing goods good by good
  at node prices (`finalUse` / `gross_ok` at a moving list), making the
  core's one utility a composite whose worth moves by node, and deriving
  the next node's `(K, L, C)` from this node's baskets are all OPEN, as in
  `CoreGoodsUnlikeParts` and `CoreGoods`.
- **What replaces worth-one is not chosen.** Renormalising the baskets node
  by node makes the physical basket of capital itself move, and then `Mix`,
  the capital stock account and the claims on it must be restated; keeping
  fixed baskets makes `cap` / `chip` / `run` / `adm` worths move by their
  unlike contents (`worthOf_twoN_strictAnti`). Either choice, and a
  sufficiency theorem for `MixAt` at node prices (the
  `CoreGoods.final_nonneg` / `goods_node` role of `Mix`), are OPEN.
- **Route B equilibrium OPEN.** A new `(z', a')` with eating reduced by the
  mending cost at every node, `BasketEq` and votes at the reduced baskets,
  the `Mix` / `final_nonneg` shrink condition rechecked at reduced total
  eating (strictly harder), the bound `∑ mendCost ≤ ∑ eats` at every node,
  and bearer (proportional to eating, `eatCut_borne_sum`) against payer
  (proportional to claims, `CoreGoodsMend.mendCost_payer_shares`)
  reconciled. The node accounting here is not that theorem.
- **Route C identification OPEN.** `hitPhys` is proved equal in worth to
  the loss at `CoreGoods.price Q`; no theorem identifies the delivered good
  with the damaged stock's own units (`CoreSectors.pK` fixed parts against
  `CoreGoods.part`, which moves with final use), shows administration from
  the smaller basket still administers, or derives the levy split / vote
  unchanged when damage arrives as goods rather than administration. At
  node prices the worth of `hitPhys` would move with the node's stocks as
  well; that restatement is OPEN.
- **Unlike parts in general are not shown to move a price.**
  `CoreGoodsUnlikeParts.unlikeParts_exists_sector` gives a sector holding
  unlike parts; `twoN` gives one network whose price and basket worths
  move. Necessity of `LikeParts` for a fixed list in general is OPEN, as
  recorded in `CoreGoodsLikeParts`.

## Goods + sectors / growth / families: the join blockers

Named here so the next round states them, not around them. The assembly
shape already drafted in `CoreGoodsJoins` (`goods_one_economy_PARTIAL`,
`goods_wear_PARTIAL`, `GoodsNetBridge`, all PARTIAL / OPEN there) puts many
goods beside named stocks, growth and families as a second accounting of
the same value; the blockers to identifying the two accountings are:

1. **Sectors — prices.** `CoreGoods.price Q` is constant in the node;
   `CoreSectors.price N Y K L C` / `nodePrice N K L C` moves with the
   stocks when parts are unlike (`no_fixed_price_bridge_twoN_NEGATIVE`).
   Growth makes this bite at every date, not two: capital grows along the
   path, so the sector list moves along the path while the goods list
   stands still.
2. **Sectors — technology.** Sector goods inputs are Cobb–Douglas
   (`CoreSectors.mk`, parts `N.M g h`, value-added parts `N.α / N.ω / N.γ`);
   goods inputs are fixed amounts `Q.A` with fixed value added `Q.b`.
   `Q.A g h * gross N K L C h = CoreSectors.inter N K L C g h` for all
   stocks forces the input shares to stand still as stocks move, which is
   the like-parts condition again. No identification is proved; the
   one-level bridge (`A = 0`, prices recorded as value added) claims no
   input structure.
3. **Sectors — stocks and baskets.** The capital basket `Q.cap` against the
   stock split `CoreSectors.pK N`, `Q.chip` against `CoreSectors.pC N`,
   `Q.adm` against the levy shares, and labour with no basket field in
   `CoreGoods.Goods` at all. `CoreGoods.part` moves with final use;
   `pK` is fixed. Mend routes B and C inherit this: `mendPhys` / `hitPhys`
   are received by a stock in worth, not yet in the stock's own units.
4. **Sectors — tastes.** Household tastes `Q.θ j` against the one final
   good `N.θ`: identification needs like tastes `∀ j, Q.θ j = N.θ` or a
   per-household final-good aggregator in the stock / output account.
   Unlike tastes stand in `CoreGoods` (`twoG` witness); they are not yet
   the sectors' final good.
5. **Growth.** In the growth join the plan is scaled,
   `levZ … z n 0` between `m0 * (Γ * H) ^ n.1` and `M * (Γ * H) ^ n.1`
   (`CoreOneEconomy.one_economy`, `GrowEq`), and the goods side is reached
   by dividing the bands back to plain units and applying
   `CoreGoods.lean_part` / `CoreGoods.goods_node` / `CoreGoods.basket_eq`.
   That works because `CoreGoods.price Q` does not move. At node prices the
   basket worths move non-homogeneously as `(K, L, C)` grow at unlike
   rates, so the shrink bound and `Mix` would have to be rechecked node by
   node against a moving list, and the divided bands no longer describe
   the same baskets. No `lean_part` at node prices exists. OPEN.
6. **Families.** `CoreFamilies.PeopleOK` / `FamilyLoop` quantify over
   household sets `People S I L` for varying `L`, while `Goods G I` fixes
   the household type `I`, its tastes `Q.θ`, and total eating as a sum over
   the fixed `I`. People being born changes who eats, who bears the route
   B cut (`eatCut_borne_sum` sums over the fixed `I`), and whose basket is
   best; no theorem restates `GoodsNode` / `BasketEq` / route B bearing
   for a household set that changes by node. OPEN.
7. **Mending inside the joined balance.** `CoreGoods.finalUse` must carry
   the mending flow as a named use of each good and the single wear rate
   `(1 - δ)` must split per stock (`CoreWear.one_rate_NEGATIVE`); routes B
   and C name the receiver at the old prices for one node, but neither is
   yet inside a growth / families equilibrium, and route B changes the
   equilibrium it would have to live in. OPEN.

Until 1–4 are settled (like parts, or node prices inside `Goods`), 5–7
cannot be closed by assembly: each would restate `Mix`, the bands or the
bearer sums against a moving price list or a changing household set.

## Reuse audit (exact names read as text in the drafts)

- `CoreGoodsLikeParts`: `LikeParts`, `SameMix`, `LikeBaskets`,
  `likeParts_iff_sameMix`, `price_fixed_of_likeParts`, `twoN_not_likeParts`,
  `twoG_not_likeBaskets_NEGATIVE`.
- `CoreGoodsUnlikeParts`: `UnlikeParts`, `UnlikeBaskets`, `nodePrice`,
  `worthOf`, `MixAt`, `NodePiece`, `unlikeParts_exists_sector`,
  `worthOf_const_of_likeParts`, `mixAt_const_of_likeParts`,
  `node_loop_piece`, `unlike_loop_nodes`, `nodePrice_twoN_one_lt`,
  `worthOf_twoN_strictAnti`, `worth_one_both_nodes_NEGATIVE`,
  `lean_bound_loosens_twoN`, `unlike_loop_witness`.
- `CoreGoodsMendRoutesBC`: `mendCutShare`, `eatCut`, `eatCut_value`,
  `eatCut_borne_sum`, `mend_from_eating`,
  `reduced_basket_not_best_NEGATIVE`, `mendCutShare_gt_one_NEGATIVE`,
  `hitPhys`, `admDamage`, `hitPhys_value`, `admDamage_value`,
  `hit_delivered`, `hit_on_top_NEGATIVE`,
  `twoG_admDamage_ne_hitPhys_NEGATIVE`, `hit_goods_delivered_node`.
- `CoreGoodsMend`: `mendPhys`, `mendCost`, `mend_receiver_iff`,
  `mendCost_payer_shares`. `CoreGoods`: `Goods`, `GoodsReg`, `Mix`,
  `GoodsNode`, `price`, `finalUse`, `gross`, `basket`, `comp`, `twoG`.
  `CoreSectors`: `Net`, `NetReg`, `lam`, `twoN`. `CoreHits`: `loss`.
- Named in the blockers only, not imported or applied here:
  `CoreGoodsJoins.goods_one_economy_PARTIAL`,
  `CoreGoodsJoins.goods_wear_PARTIAL`, `CoreGoodsJoins.GoodsNetBridge`,
  `CoreOneEconomy.one_economy`, `CoreGoods.lean_part`,
  `CoreGoods.goods_node`, `CoreGoods.basket_eq`, `CoreFamilies.PeopleOK`,
  `CoreFamilies.FamilyLoop`, `CoreWear.one_rate_NEGATIVE`,
  `CoreSectors.inter`, `CoreSectors.pK`, `CoreSectors.pC`,
  `CoreGoods.part`.
-/

namespace CoreGoodsUnlikeJoin

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreJointTuple
open CoreGoods (Goods GoodsReg Mix GoodsNode BasketEq finalUse gross basket comp worth
  twoG twoG_reg twoG_price)
open CoreHits (loss pays HitNode hit_node)
open CoreGoodsMend (mendPhys mendCost MendGoodsNode mend_goods_node hit_goods_node
  mend_named_final_use mend_receiver_iff finalUse_value mendCost_payer_shares)

variable {G I : Type*} [Fintype G] [DecidableEq G]

/-! ## The conditional node join -/

/-- **One node, unlike parts and unlike baskets, sector piece and both mend
routes (conditional package).** Unlike parts and unlike baskets; the sector
conclusions at this node's stocks and node prices; route B gross balance,
value added, cut worth and borne sum at the goods' fixed prices; route C
gross balance, value added, delivered-good worth and administration-part
worth at the goods' fixed prices. The two price lists are joined at the
node, not identified — see the header limits. -/
structure UnlikeJoinNode {Nd κ J : Type*} [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype J] (N : CoreSectors.Net G) (ν : G → ℝ)
    (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)
    (Q : Goods G I) (x : G → ℝ) (n : Nd) (K L C : ℝ) : Prop where
  unlikeParts : CoreGoodsUnlikeParts.UnlikeParts N
  unlikeBaskets : CoreGoodsUnlikeParts.UnlikeBaskets Q
  nodePiece : CoreGoodsUnlikeParts.NodePiece N K L C
  routeB_balance : ∀ g, gross Q (fun g => finalUse Q V z a n g
        - CoreGoodsMendRoutesBC.eatCut N ν V z a Q n g
        + mendPhys N ν V z n g) g
      = ∑ h, Q.A g h * gross Q (fun g => finalUse Q V z a n g
          - CoreGoodsMendRoutesBC.eatCut N ν V z a Q n g
          + mendPhys N ν V z n g) h
        + (finalUse Q V z a n g
          - CoreGoodsMendRoutesBC.eatCut N ν V z a Q n g
          + mendPhys N ν V z n g)
  routeB_valueAdded : ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
        - CoreGoodsMendRoutesBC.eatCut N ν V z a Q n g
        + mendPhys N ν V z n g) h
      = yN V plain z n
  routeB_cutWorth : ∑ g, CoreGoods.price Q g
        * CoreGoodsMendRoutesBC.eatCut N ν V z a Q n g
      = ∑ g, mendCost Q N ν V z n g
  routeB_borneSum : ∑ j, CoreGoodsMendRoutesBC.mendCutShare N ν V z a Q n
        * eats V z a j n
      = ∑ g, mendCost Q N ν V z n g
  routeC_balance : ∀ g, gross Q (fun g => finalUse Q V z a n g
        - CoreGoodsMendRoutesBC.admDamage V z x Q n g
        + CoreGoodsMendRoutesBC.hitPhys V z x Q n g) g
      = ∑ h, Q.A g h * gross Q (fun g => finalUse Q V z a n g
          - CoreGoodsMendRoutesBC.admDamage V z x Q n g
          + CoreGoodsMendRoutesBC.hitPhys V z x Q n g) h
        + (finalUse Q V z a n g
          - CoreGoodsMendRoutesBC.admDamage V z x Q n g
          + CoreGoodsMendRoutesBC.hitPhys V z x Q n g)
  routeC_valueAdded : ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
        - CoreGoodsMendRoutesBC.admDamage V z x Q n g
        + CoreGoodsMendRoutesBC.hitPhys V z x Q n g) h
      = yN V plain z n
  routeC_deliveredWorth : ∑ g, CoreGoods.price Q g
        * CoreGoodsMendRoutesBC.hitPhys V z x Q n g
      = ∑ g, loss V z x n g
  routeC_admWorth : ∑ g, CoreGoods.price Q g
        * CoreGoodsMendRoutesBC.admDamage V z x Q n g
      = ∑ g, loss V z x n g

/-- **The node join assembled (conditional, as stated).** Every field is an
existing draft theorem applied by name: `node_loop_piece` for the sector
piece, `mend_from_eating` and `eatCut_borne_sum` for route B, `hit_delivered`
and `admDamage_value` for route C. The hypotheses are exactly theirs:
unlike parts and baskets named, positive stocks, a goods node, nonnegative
final use before and after each route's replacement, nonzero output and
total eating. No equilibrium at reduced eating, no identification of the
two price lists, and no derivation of the next node's stocks is claimed —
those are the OPEN joins in the header. -/
theorem unlikeJoinNode_of_node {Nd κ J : Type*} [Fintype I] [DecidableEq I]
    [Fintype κ] [Fintype J] [Nonempty G]
    {N : CoreSectors.Net G} (r : CoreSectors.NetReg N)
    (hl : ∀ g, 0 < CoreSectors.lam N g)
    {ν : G → ℝ} {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}
    {Q : Goods G I} (rq : GoodsReg Q) {x : G → ℝ} {n : Nd} {K L C : ℝ}
    (hunlikeParts : CoreGoodsUnlikeParts.UnlikeParts N)
    (hunlikeBaskets : CoreGoodsUnlikeParts.UnlikeBaskets Q)
    (hK : 0 < K) (hL : 0 < L) (hC : 0 < C)
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) (hE : (∑ j, eats V z a j n) ≠ 0)
    (hdB' : ∀ g, 0 ≤ finalUse Q V z a n g
      - CoreGoodsMendRoutesBC.eatCut N ν V z a Q n g
      + mendPhys N ν V z n g)
    (hdC' : ∀ g, 0 ≤ finalUse Q V z a n g
      - CoreGoodsMendRoutesBC.admDamage V z x Q n g
      + CoreGoodsMendRoutesBC.hitPhys V z x Q n g) :
    UnlikeJoinNode N ν V z a Q x n K L C := by
  obtain ⟨hbalB, hvalB, hcutB⟩ :=
    CoreGoodsMendRoutesBC.mend_from_eating rq hG hd hY hE hdB'
  obtain ⟨hbalC, hvalC, hhitC⟩ :=
    CoreGoodsMendRoutesBC.hit_delivered rq hG hd hY hdC'
  exact ⟨hunlikeParts, hunlikeBaskets,
    CoreGoodsUnlikeParts.node_loop_piece r hl hK hL hC,
    hbalB, hvalB, hcutB, CoreGoodsMendRoutesBC.eatCut_borne_sum hE,
    hbalC, hvalC, hhitC, CoreGoodsMendRoutesBC.admDamage_value rq n⟩

/-- **Node by node beside unlike parts and baskets.** With stocks `K n`,
`L n`, `C n` at each node, unlike parts and unlike baskets stand and the
sector piece holds at every node (`unlike_loop_nodes`). This is not a loop:
nothing derives one node's stocks from another node's baskets, balances
goods at node prices, or joins claims and household baskets across nodes. -/
theorem unlikeJoin_nodes {Nd : Type*} [Nonempty G]
    {N : CoreSectors.Net G} (r : CoreSectors.NetReg N)
    (hl : ∀ g, 0 < CoreSectors.lam N g)
    {Q : Goods G I}
    (hunlikeParts : CoreGoodsUnlikeParts.UnlikeParts N)
    (hunlikeBaskets : CoreGoodsUnlikeParts.UnlikeBaskets Q)
    {K L C : Nd → ℝ}
    (hK : ∀ n, 0 < K n) (hL : ∀ n, 0 < L n) (hC : ∀ n, 0 < C n) (n : Nd) :
    CoreGoodsUnlikeParts.UnlikeParts N
      ∧ CoreGoodsUnlikeParts.UnlikeBaskets Q
      ∧ CoreGoodsUnlikeParts.NodePiece N (K n) (L n) (C n) :=
  ⟨hunlikeParts, hunlikeBaskets,
    CoreGoodsUnlikeParts.unlike_loop_nodes r hl hK hL hC n⟩

/-! ## Witness and the lean bound -/

/-- **Witness (repackaged from `unlike_loop_witness`).** Two nodes, capital
`1` then `2`: unlike parts, unlike baskets, `GoodsReg` and `Mix (1 / 2)` at
the fixed prices, capital basket worth one at both nodes' sector prices,
compute / running-compute / administration baskets each worth strictly less
at the second node, compute basket not worth one at both, sector piece at
both nodes. Unlike baskets' worths move by their unlike contents; no one
list of basket worths serves both nodes, and no mend route is witnessed
here — routes B and C enter only through `unlikeJoinNode_of_node`'s named
hypotheses. -/
theorem unlikeJoin_witness :
    CoreGoodsUnlikeParts.UnlikeParts CoreSectors.twoN
      ∧ CoreGoodsUnlikeParts.UnlikeBaskets (twoG (1 / 2) ![1, 1 / 2])
      ∧ GoodsReg (twoG (1 / 2) ![1, 1 / 2])
      ∧ Mix (1 / 2) (twoG (1 / 2) ![1, 1 / 2])
      ∧ CoreGoodsUnlikeParts.worthOf
            (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 1 1 1)
            (twoG (1 / 2) ![1, 1 / 2]).cap = 1
      ∧ CoreGoodsUnlikeParts.worthOf
            (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 2 1 1)
            (twoG (1 / 2) ![1, 1 / 2]).cap = 1
      ∧ CoreGoodsUnlikeParts.worthOf
              (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 2 1 1)
              (twoG (1 / 2) ![1, 1 / 2]).chip
            < CoreGoodsUnlikeParts.worthOf
              (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 1 1 1)
              (twoG (1 / 2) ![1, 1 / 2]).chip
      ∧ CoreGoodsUnlikeParts.worthOf
              (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 2 1 1)
              (twoG (1 / 2) ![1, 1 / 2]).run
            < CoreGoodsUnlikeParts.worthOf
              (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 1 1 1)
              (twoG (1 / 2) ![1, 1 / 2]).run
      ∧ CoreGoodsUnlikeParts.worthOf
              (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 2 1 1)
              (twoG (1 / 2) ![1, 1 / 2]).adm
            < CoreGoodsUnlikeParts.worthOf
              (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 1 1 1)
              (twoG (1 / 2) ![1, 1 / 2]).adm
      ∧ CoreGoodsUnlikeParts.NodePiece CoreSectors.twoN 1 1 1
      ∧ CoreGoodsUnlikeParts.NodePiece CoreSectors.twoN 2 1 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h11, h12⟩ :=
    CoreGoodsUnlikeParts.unlike_loop_witness
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, h12⟩

/-- **The lean bound moves with the node.** For `s > 0` and a basket
containing good `1`, the `MixAt`-style bound is strictly smaller at capital
`2` than at capital `1` (`lean_bound_loosens_twoN`). A lean condition
checked at one node's prices is a different condition at the other node;
neither direction of sufficiency at node prices is claimed. -/
theorem lean_bound_loosens_join {s : ℝ} (hs : 0 < s) {x : Fin 2 → ℝ}
    (hx : 0 < x 1) :
    s * (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 2 1 1 1 * x 1)
      < s * (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 1 1 1 1 * x 1) :=
  CoreGoodsUnlikeParts.lean_bound_loosens_twoN hs hx

/-! ## NEGATIVE -/

/-- **NEGATIVE: worth one cannot be carried across both nodes.** A fixed
basket containing good `1` is not worth one at capital `1` and at capital
`2` (`worth_one_both_nodes_NEGATIVE`), so the worth-one conditions of
`GoodsReg` cannot all hold at node prices across nodes for fixed physical
baskets. This is the obstruction any unlike-parts loop must answer, by
renormalising baskets, restating the stock account, or another named
choice — OPEN. -/
theorem worth_one_both_nodes_join_NEGATIVE {x : Fin 2 → ℝ} (hx : 0 < x 1) :
    ¬ (CoreGoodsUnlikeParts.worthOf
          (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 1 1 1) x = 1
      ∧ CoreGoodsUnlikeParts.worthOf
          (CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN 2 1 1) x = 1) :=
  CoreGoodsUnlikeParts.worth_one_both_nodes_NEGATIVE hx

/-- **NEGATIVE: no fixed goods price list is the sector list at every
stock.** For any goods system `Q` on `Fin 2`, `CoreGoods.price Q` is not
`nodePrice CoreSectors.twoN K L C` for all `(K, L, C)`: good `1`'s sector
price falls from capital `1` to capital `2`
(`nodePrice_twoN_one_lt`), while the goods list stands still. The price
field of a goods–sectors bridge is therefore false as stated for unlike
parts; under like parts the sector list stands still instead
(`price_fixed_of_likeParts`), and identifying it with a named `Q`'s list is
then a further, still open, step. -/
theorem no_fixed_price_bridge_twoN_NEGATIVE (Q : Goods (Fin 2) I) :
    ¬ ∀ (K L C : ℝ) (g : Fin 2),
      CoreGoods.price Q g
        = CoreGoodsUnlikeParts.nodePrice CoreSectors.twoN K L C g := by
  intro hbridge
  have h1 := hbridge 1 1 1 1
  have h2 := hbridge 2 1 1 1
  have hlt := CoreGoodsUnlikeParts.nodePrice_twoN_one_lt
  rw [← h1, ← h2] at hlt
  exact lt_irrefl _ hlt

/-- **NEGATIVE: route B at the old spending.** Drop the fall in eating: the
reduced basket is strictly worse than the old basket whenever the share and
the household's eating are positive
(`reduced_basket_not_best_NEGATIVE`). Route B therefore cannot keep the old
`(z, a)`; its equilibrium at reduced eating is a new theorem, OPEN. -/
theorem routeB_old_spending_join_NEGATIVE {Nd κ J : Type*} [Fintype I]
    [DecidableEq I] [Fintype κ] [Fintype J]
    {N : CoreSectors.Net G} {ν : G → ℝ} {V : VTree Nd I κ J}
    {z : Plan Nd} {a : I → Nd → ℝ} {Q : Goods G I} (rq : GoodsReg Q)
    {n : Nd} (j : I) (he : 0 < eats V z a j n)
    (hλ0 : 0 < CoreGoodsMendRoutesBC.mendCutShare N ν V z a Q n)
    (hλ1 : CoreGoodsMendRoutesBC.mendCutShare N ν V z a Q n ≤ 1) :
    comp (Q.θ j)
        (basket Q j
          ((1 - CoreGoodsMendRoutesBC.mendCutShare N ν V z a Q n)
            * eats V z a j n))
      < comp (Q.θ j) (basket Q j (eats V z a j n)) :=
  CoreGoodsMendRoutesBC.reduced_basket_not_best_NEGATIVE rq j he hλ0 hλ1

/-- **NEGATIVE: eating alone cannot pay more than eating.** Drop
`∑ mendCost ≤ ∑ eats`: the route B share exceeds one and remaining spending
is negative (`mendCutShare_gt_one_NEGATIVE`). The bound is an extra
condition the loop does not yet supply. -/
theorem routeB_share_gt_one_join_NEGATIVE {Nd κ J : Type*} [Fintype I]
    [DecidableEq I] [Fintype κ] [Fintype J]
    {N : CoreSectors.Net G} {ν : G → ℝ} {V : VTree Nd I κ J}
    {z : Plan Nd} {a : I → Nd → ℝ} {Q : Goods G I} {n : Nd}
    (hE : 0 < ∑ j, eats V z a j n)
    (hgt : ∑ j, eats V z a j n < ∑ g, mendCost Q N ν V z n g) :
    1 < CoreGoodsMendRoutesBC.mendCutShare N ν V z a Q n
      ∧ (1 - CoreGoodsMendRoutesBC.mendCutShare N ν V z a Q n)
          * (∑ j, eats V z a j n) < 0 :=
  CoreGoodsMendRoutesBC.mendCutShare_gt_one_NEGATIVE hE hgt

/-- **NEGATIVE: no free receiver on route C.** Drop the removal of the
administration part: the delivered damage good added on top does not leave
value added equal to output (`hit_on_top_NEGATIVE`). Some named use must
give way, and on route C it is `admDamage`, worth exactly the loss. -/
theorem routeC_on_top_join_NEGATIVE {Nd κ J : Type*} [Fintype I]
    [DecidableEq I] [Fintype κ] [Fintype J]
    {V : VTree Nd I κ J} {z : Plan Nd} {a : I → Nd → ℝ}
    {Q : Goods G I} (rq : GoodsReg Q) {x : G → ℝ} {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) (hloss : ∀ g, 0 ≤ loss V z x n g)
    {g : G} (hg : 0 < loss V z x n g) :
    ¬ ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
        + CoreGoodsMendRoutesBC.hitPhys V z x Q n g) h
      = yN V plain z n :=
  CoreGoodsMendRoutesBC.hit_on_top_NEGATIVE rq hG hd hY hloss hg

end CoreGoodsUnlikeJoin

#print axioms CoreGoodsUnlikeJoin.unlikeJoinNode_of_node
#print axioms CoreGoodsUnlikeJoin.unlikeJoin_nodes
#print axioms CoreGoodsUnlikeJoin.unlikeJoin_witness
#print axioms CoreGoodsUnlikeJoin.lean_bound_loosens_join
#print axioms CoreGoodsUnlikeJoin.worth_one_both_nodes_join_NEGATIVE
#print axioms CoreGoodsUnlikeJoin.no_fixed_price_bridge_twoN_NEGATIVE
#print axioms CoreGoodsUnlikeJoin.routeB_old_spending_join_NEGATIVE
#print axioms CoreGoodsUnlikeJoin.routeB_share_gt_one_join_NEGATIVE
#print axioms CoreGoodsUnlikeJoin.routeC_on_top_join_NEGATIVE
