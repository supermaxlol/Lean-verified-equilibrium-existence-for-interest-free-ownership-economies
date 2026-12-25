/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods
import CoreWear
import CoreHits

/-!
# Mending a sector's stock, joined to many goods, prices and tastes

`CoreWear` mends each sector's stock with its own good: the part `ν g` of what the
sector makes never leaves it, each stock wears at its own rate, and the mending is
put back into that stock, holder by holder. `CoreHits` mends damage out of the same
date's output and levies what it costs beside the institution's levy, so named people
pay in full. `CoreGoods` has many goods that use each other up, a price for each,
households with unlike tastes and unlike baskets, and every good used up by named
uses. Its limit is stated there: capital is one basket that moves freely, and a
sector's stock is only an account of its part.

This file joins the mending to the many goods at one node and in one equilibrium,
and names exactly where the join stops.

## PROVED

- `mendPhys`, `mend_value`: the physical amount of its own good that sector `g`
  spends mending its stock, and its worth in units of the final good,
  `ν g / (1 - ν g)` times the sector's sales part `lam N g` of output. This is
  `CoreWear.mend`, reused, not reproved.
- `mend_goods_node`: at one node of the core, on one plan and one list of claims,
  the many goods balance good by good at their prices, each household has the best
  basket for its tastes (`CoreGoods.goods_node`), and each sector's stock rolls on
  less its own wear plus its mending and its new capital, holder by holder, every
  stock returning the same (`CoreWear.wear_node`).
- `mend_goods_loop`: one equilibrium with no last date in which all of that holds
  at every node, for any productive goods and any tastes that lean enough (`Mix`),
  with plans and votes also standing in baskets (`CoreGoods.basket_eq`). The number
  `s < 1` is found before any goods are named (`CoreGoods.lean_part`).
- `hit_goods_node`: damage mended at the same node (`CoreHits.hit_node`). The named
  people pay the whole loss, and the loss is inside the many-goods balance: it is
  part of what the administration basket receives, because the levy at the node is
  the institution's levy and the damage together.
- `mend_receiver_iff`, `mend_named_final_use`: the exact receiver and cost. Put
  the mending into the many-goods final use as a named term, good by good, and
  let a named vector `r` of other final uses give way. The value of final use is
  still output if and only if what gives way is worth, at the goods' prices,
  exactly what the mending costs at those prices.
- `claim_share_sum`, `mend_payer_shares`, `mendCost_payer_shares`: who pays.
  Each holder of a stock bears that stock's mending by its claim share
  (`CoreWear.WearNode.roll_claim`), and the shares add up to the whole mending:
  in units of the final good, and at the many goods' prices, sector by sector
  and in total. For damage, `hit_goods_node` has the named payers' shares
  adding up to the whole loss (`CoreHits.HitNode.paid`).
- `mend_goods_witness`: yearly numbers, two sectors and two goods. Tastes are
  unlike, only the second stock is worn by use and mended, it wears faster at every
  node, and its mending is a positive amount of its own good, priced at one, worth
  a sixteenth of output in units of the final good: a fifth of what it makes,
  against a sales part of a quarter.

## NEGATIVE

- `mend_on_top_NEGATIVE`: the mending cannot be added on top of the final uses
  `CoreGoods` already names, with eating, investment, compute and the levy all as
  they are. Gross output for that final use would add value worth output plus the
  mending's cost at the goods' prices, which is more than output whenever some
  sector mends a positive amount. A named use must give way, or the goods, their
  inputs or their prices must change. There is no free receiver.
- `payer_share_NEGATIVE`: drop the condition that the payer shares add up to
  one. Then the payments do not add up to a nonzero mending cost: somebody
  underpays or overpays by exactly the missing share of the cost.

## Limits

- **PARTIAL as a physical join, and the missing receiver is named.** In
  `mend_goods_node` and `mend_goods_loop` the mending is a named use of the
  sector's own good in `CoreWear`'s account and is received by that sector's
  stock. It is not a term in `CoreGoods`' good-by-good balance, whose final use
  already exhausts output. `mend_receiver_iff` says what any such term must
  displace, at the goods' prices, and `mend_on_top_NEGATIVE` says it cannot simply
  be added. Which named use gives way in equilibrium — eating, new capital,
  compute, administration, or the inputs and prices themselves, with the mending
  as an own-input of the sector — is **OPEN**. No equilibrium with that choice made
  is claimed here.
- Damage has the same receiver gap in the other direction. In `hit_goods_node`
  the cost is paid in full by named people and sits inside the administration
  basket's receipt in the goods balance; the goods received there are the
  administration basket, not a mending good received by the damaged stock. The
  stock is restored by the cancellation in `CoreHits.HitNode.roll`, as its own
  limits state. A mending good delivered to the damaged stock, priced good by
  good, is **OPEN**.
- The sector stocks that stay where they were put are `CoreSectors`' stocks, in
  fixed parts `pK` of capital. In `CoreGoods` a sector's part of capital moves
  with final use. No theorem here makes the two parts one, and unlike parts with
  unlike baskets together stay OPEN, as in `CoreGoods`.
- The limits of `CoreWear`, `CoreHits` and `CoreGoods` stay: age wears every
  stock at one rate, a stock is mended with its own sector's good by a fixed part
  of what it makes, damage is mended at once, tastes are Cobb-Douglas, inputs are
  used in fixed amounts, and hours are fixed.
-/

namespace CoreGoodsMend

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreJointTuple CompleteLoopVoteNode
open CoreSectors (Net NetReg lam sα sω sγ netD net_base SectorLoop claim stock
  twoN twoN_reg twoN_pos twoN_parts twoN_lam ownD ownD_base)
open CoreGoods (Goods GoodsReg Mix GoodsNode BasketEq finalUse gross twoG twoG_reg twoG_price)
open CoreWear (worn mend rate WearNode wear_node wear_loop worn_reg useW useW_lt rate_eq)
open CoreHits (loss pays HitNode hit_node)

variable {G : Type*} [Fintype G] [DecidableEq G] {I : Type*}

section Node

variable {Nd κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable (N : Net G) (ν : G → ℝ) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-- **What sector `g` spends of its own good to mend its stock**, in units of that
good: the part `ν g` of all it makes, written against what leaves the sector. -/
noncomputable def mendPhys (n : Nd) (g : G) : ℝ :=
  ν g / (1 - ν g) * CoreSectors.made (worn N ν) V z n g

variable {N ν V z a}

/-- **What the mending of sector `g` costs at the many goods' prices.** -/
noncomputable def mendCost (Q : Goods G I) (N : Net G) (ν : G → ℝ) (V : VTree Nd I κ J)
    (z : Plan Nd) (n : Nd) (g : G) : ℝ :=
  CoreGoods.price Q g * mendPhys N ν V z n g

/-- **The mending is never negative (PROVED)** when no part `ν g` is. -/
theorem mendPhys_nonneg (hν0 : ∀ g, 0 ≤ ν g) (hν : ∀ g, ν g < 1) (n : Nd) (g : G) :
    0 ≤ mendPhys N ν V z n g :=
  mul_nonneg (div_nonneg (hν0 g) (sub_nonneg.2 (hν g).le))
    (CoreSectors.gross_pos (worn N ν) _ _ _ g).le

/-- **The mending is positive (PROVED)** where the sector's use wears its stock. -/
theorem mendPhys_pos {g : G} (h0 : 0 < ν g) (h1 : ν g < 1) (n : Nd) :
    0 < mendPhys N ν V z n g :=
  mul_pos (div_pos h0 (sub_pos.2 h1)) (CoreSectors.gross_pos (worn N ν) _ _ _ g)

/-- **What the mending is worth (PROVED).** In units of the final good it is
`ν g / (1 - ν g)` times the sector's part of output. This is `CoreWear.mend`. -/
theorem mend_value (n : Nd) (g : G) :
    mend N ν V z n g = ν g / (1 - ν g) * lam N g * yN V plain z n := by
  have h1 : CoreSectors.pr' (worn N ν) V z n g * CoreSectors.made (worn N ν) V z n g
      = lam N g * yN V plain z n :=
    div_mul_cancel₀ _ (CoreSectors.gross_pos (worn N ν) _ _ _ g).ne'
  unfold mend
  rw [show CoreSectors.pr' (worn N ν) V z n g
      * (ν g / (1 - ν g) * CoreSectors.made (worn N ν) V z n g)
      = ν g / (1 - ν g)
        * (CoreSectors.pr' (worn N ν) V z n g * CoreSectors.made (worn N ν) V z n g) by ring,
    h1]
  ring

/-- **Many goods and mended stocks at one node.** The goods balance good by good
and each household has its best basket; each stock rolls on less its own wear,
plus its mending and its new capital. -/
structure MendGoodsNode (Q : Goods G I) (N : Net G) (ν : G → ℝ) (V : VTree Nd I κ J)
    (z : Plan Nd) (a : I → Nd → ℝ) (n : Nd) : Prop where
  /-- every good used up by named uses, prices, tastes and best baskets -/
  goods : GoodsNode Q V z a n
  /-- each stock's own wear, its mending, its holders and its return -/
  wear : WearNode N ν V z a n
  /-- no sector mends a negative amount of its own good -/
  mend_nonneg : ∀ g, 0 ≤ mendPhys N ν V z n g

/-- **Mending joined to many goods at a node (PROVED).** One node, one plan and
one list of claims carry both accounts: the many goods with their prices and
tastes, and the sector stocks with their own wear and mending. -/
theorem mend_goods_node [Nonempty G] [DecidableEq J] {Q : Goods G I} {lbar s : ℝ}
    (r : NetReg N) (rq : GoodsReg Q) (hν0 : ∀ g, 0 ≤ ν g) (hν : ∀ g, ν g < 1)
    (hl : ∀ g, 0 < lam N g) (b : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P)
    (hA : V.P.A = CoreSectors.lvl (worn N ν)) (hα : V.P.α = sα N) (hγ : V.P.γ = sγ N)
    {n : Nd} (h : NodeLinks V z a n)
    (hlim : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j))
    (hlam : 0 ≤ V.lam n) (hm : Mix s Q) (he : ∀ j, 0 ≤ eats V z a j n)
    (hs : (1 - V.P.δ) * kN V plain z n - z n 0 ≤ s * ∑ j, eats V z a j n) :
    MendGoodsNode Q N ν V z a n :=
  ⟨CoreGoods.goods_node rq b hprod h hlam hm he hs,
    wear_node r hν hl b hprod hA hα hγ h hlim,
    fun g => mendPhys_nonneg hν0 hν n g⟩

/-- **Damage mended at the same node, and where its cost sits (PROVED).** The
many goods and the mended stocks hold as in `mend_goods_node`, the damage to each
stock is mended and paid in full by named people, and in the goods balance the
whole loss is inside what the administration basket receives: the levy at the
node is the institution's levy `L` and the damage together. The goods received
there are the administration basket, not a mending good received by the damaged
stock. -/
theorem hit_goods_node [Nonempty G] [DecidableEq J] {Q : Goods G I} {lbar s L : ℝ}
    {x : G → ℝ} (r : NetReg N) (rq : GoodsReg Q) (hν0 : ∀ g, 0 ≤ ν g) (hν : ∀ g, ν g < 1)
    (hl : ∀ g, 0 < lam N g) (b : VoteBase V.toVData lbar) (hprod : V.prod = fixedL V.P)
    (hA : V.P.A = CoreSectors.lvl (worn N ν)) (hα : V.P.α = sα N) (hγ : V.P.γ = sγ N)
    {n : Nd} (h : NodeLinks V z a n)
    (hlim : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j))
    (hlam : 0 ≤ V.lam n) (hm : Mix s Q) (he : ∀ j, 0 ≤ eats V z a j n)
    (hs : (1 - V.P.δ) * kN V plain z n - z n 0 ≤ s * ∑ j, eats V z a j n)
    (hz : z n 2 ∈ Set.Icc (V.lo n) (V.hi n)) (hx : ∀ g, 0 ≤ x g)
    (hL : V.lam n = L + ∑ g, x g) :
    MendGoodsNode Q N ν V z a n ∧ HitNode (worn N ν) V z a x L n ∧
      (∑ j, pays V z a x n j = ∑ g, loss V z x n g) ∧
      ∑ g, CoreGoods.price Q g * (Q.adm g * (V.lam n * yN V plain z n))
        = L * yN V plain z n + ∑ g, loss V z x n g := by
  have hhit : HitNode (worn N ν) V z a x L n :=
    hit_node (worn_reg r hν) hl b hprod hA hα hγ h hlim hz hx hL
  have hsum : ∑ g, loss V z x n g = (∑ g, x g) * yN V plain z n := by
    unfold loss; rw [sum_mul]
  refine ⟨mend_goods_node r rq hν0 hν hl b hprod hA hα hγ h hlim hlam hm he hs, hhit,
    hhit.paid.2, ?_⟩
  have e : ∀ g, CoreGoods.price Q g * (Q.adm g * (V.lam n * yN V plain z n))
      = (CoreGoods.price Q g * Q.adm g) * (V.lam n * yN V plain z n) := fun g => by ring
  simp only [e]
  rw [← sum_mul, rq.adm_one, one_mul, hL, hsum]
  ring

/-! ## The receiver and the cost, exactly -/

/-- **The named final uses are worth output (PROVED).** -/
theorem finalUse_value {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) :
    ∑ g, CoreGoods.price Q g * finalUse Q V z a n g = yN V plain z n := by
  have h1 : ∑ h, Q.b h * CoreGoods.made Q V z a n h
      = ∑ g, CoreGoods.price Q g * finalUse Q V z a n g :=
    (CoreGoods.gross_ok rq hd).2.2
  have h2 : ∑ h, Q.b h * CoreGoods.made Q V z a n h = yN V plain z n := by
    have hp := hG.parts.2
    unfold CoreGoods.part at hp
    rw [← sum_div] at hp
    have := (div_eq_iff hY).1 hp
    linarith
  rw [← h1, h2]

/-- **Mending added on top adds its whole cost to value (PROVED).** Gross output
for the named final uses plus the mending, good by good, adds value worth output
plus what the mending costs at the goods' prices. -/
theorem mend_on_top_value {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) (hm : ∀ g, 0 ≤ mendPhys N ν V z n g) :
    ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g + mendPhys N ν V z n g) h
      = yN V plain z n + ∑ g, mendCost Q N ν V z n g := by
  have h1 := (CoreGoods.gross_ok rq
    (fun g => add_nonneg (hd g) (hm g))).2.2
  rw [h1]
  have e : ∀ g, CoreGoods.price Q g * (finalUse Q V z a n g + mendPhys N ν V z n g)
      = CoreGoods.price Q g * finalUse Q V z a n g + mendCost Q N ν V z n g :=
    fun g => by unfold mendCost; ring
  simp only [e]
  rw [sum_add_distrib, finalUse_value rq hG hd hY]

/-- **NEGATIVE: no free receiver (PROVED).** With eating, investment, compute and
the levy as they are, the mending cannot also be a final use of the many goods:
value added would pass output by the mending's cost at the goods' prices. A named
use must give way, or the goods, their inputs or their prices must change. -/
theorem mend_on_top_NEGATIVE {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) (hm : ∀ g, 0 ≤ mendPhys N ν V z n g)
    {g : G} (hg : 0 < mendPhys N ν V z n g) :
    ¬ ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g + mendPhys N ν V z n g) h
      = yN V plain z n := by
  have hcost : 0 < ∑ i, mendCost Q N ν V z n i := by
    refine sum_pos' (fun i _ => mul_nonneg (CoreGoods.price_pos rq i).le (hm i))
      ⟨g, mem_univ g, ?_⟩
    exact mul_pos (CoreGoods.price_pos rq g) hg
  rw [mend_on_top_value rq hG hd hY hm]
  intro h
  linarith

/-- **The exact receiver and cost (PROVED).** Put the mending into final use and
let the named vector `r` of other final uses give way, the result staying
nonnegative good by good. Value added is output if and only if what gives way is
worth, at the goods' prices, exactly what the mending costs at those prices. So a
receiver inside the goods balance exists only by displacing a named use of equal
worth; which use that is in equilibrium is not decided here. -/
theorem mend_receiver_iff {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) {r : G → ℝ}
    (hd' : ∀ g, 0 ≤ finalUse Q V z a n g - r g + mendPhys N ν V z n g) :
    (∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g - r g + mendPhys N ν V z n g) h
        = yN V plain z n)
      ↔ ∑ g, CoreGoods.price Q g * r g = ∑ g, mendCost Q N ν V z n g := by
  have h1 := (CoreGoods.gross_ok rq hd').2.2
  have e : ∑ g, CoreGoods.price Q g
        * (finalUse Q V z a n g - r g + mendPhys N ν V z n g)
      = yN V plain z n - ∑ g, CoreGoods.price Q g * r g
        + ∑ g, mendCost Q N ν V z n g := by
    have e1 : ∀ g, CoreGoods.price Q g
          * (finalUse Q V z a n g - r g + mendPhys N ν V z n g)
        = CoreGoods.price Q g * finalUse Q V z a n g
          - CoreGoods.price Q g * r g + mendCost Q N ν V z n g :=
      fun g => by unfold mendCost; ring
    simp only [e1]
    rw [sum_add_distrib, sum_sub_distrib, finalUse_value rq hG hd hY]
  rw [h1, e]
  constructor <;> intro h <;> linarith

/-- **The mending as a named final use, good by good (PROVED).** Gross output
for the final use with the mending named in it and `r` given way balances good
by good, with `mendPhys` as its own term beside the baskets, capital, compute
and administration inside `finalUse`. Its value added is output if and only if
`r` is worth exactly the mending's cost at the goods' prices
(`mend_receiver_iff`). Which `r` the equilibrium chooses is OPEN. -/
theorem mend_named_final_use {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) {r : G → ℝ}
    (hd' : ∀ g, 0 ≤ finalUse Q V z a n g - r g + mendPhys N ν V z n g) :
    (∀ g, gross Q (fun g => finalUse Q V z a n g - r g + mendPhys N ν V z n g) g
        = ∑ h, Q.A g h * gross Q (fun g => finalUse Q V z a n g - r g
            + mendPhys N ν V z n g) h
          + (finalUse Q V z a n g - r g + mendPhys N ν V z n g))
      ∧ ((∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g - r g
              + mendPhys N ν V z n g) h
            = yN V plain z n)
          ↔ ∑ g, CoreGoods.price Q g * r g = ∑ g, mendCost Q N ν V z n g) :=
  ⟨(CoreGoods.gross_ok rq hd').2.1, mend_receiver_iff rq hG hd hY hd'⟩

/-! ## Who pays, by share -/

/-- **Claim shares add up to the whole amount (PROVED).** The holders of sector
`g`'s stock own it in full (`CoreSectors.SectorNode.owned`, inside
`CoreWear.WearNode.sectors`), so any amount `C` split among them by claim share
is paid in full, neither more nor less. -/
theorem claim_share_sum {n : Nd} (hw : WearNode N ν V z a n) (g : G) (C : ℝ) :
    ∑ j, C * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g) = C := by
  have hstock : 0 < stock (worn N ν) V z n g := hw.sectors.stocks.1 g
  calc ∑ j, C * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
      = C / stock (worn N ν) V z n g * ∑ j, claim (worn N ν) V a n g j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
    _ = C := by rw [hw.sectors.owned g]; exact div_mul_cancel₀ C hstock.ne'

/-- **The holders pay for their stock's mending in full (PROVED).** Each holder
bears the mending by its claim share, as in `CoreWear.WearNode.roll_claim`, and
the shares add up to the whole mending, sector by sector and in total. -/
theorem mend_payer_shares {n : Nd} (hw : WearNode N ν V z a n) :
    (∀ g, ∑ j, mend N ν V z n g
        * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
      = mend N ν V z n g)
      ∧ ∑ g, ∑ j, mend N ν V z n g
          * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
        = ∑ g, mend N ν V z n g :=
  ⟨fun g => claim_share_sum hw g _,
    sum_congr rfl fun g _ => claim_share_sum hw g _⟩

/-- **The same shares pay the mending's cost at the many goods' prices
(PROVED)**, sector by sector and in total. The cost there is `mendCost`, the
physical mending priced good by good; it need not equal the mending's worth in
units of the final good, `mend`, whose price is the sector's own. -/
theorem mendCost_payer_shares {Q : Goods G I} {n : Nd} (hw : WearNode N ν V z a n) :
    (∀ g, ∑ j, mendCost Q N ν V z n g
        * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
      = mendCost Q N ν V z n g)
      ∧ ∑ g, ∑ j, mendCost Q N ν V z n g
          * (claim (worn N ν) V a n g j / stock (worn N ν) V z n g)
        = ∑ g, mendCost Q N ν V z n g :=
  ⟨fun g => claim_share_sum hw g _,
    sum_congr rfl fun g _ => claim_share_sum hw g _⟩

/-- **NEGATIVE: shares that do not add up to one do not pay the cost
(PROVED).** Drop the payer condition `∑ j, s j = 1` that claim shares meet by
`claim_share_sum`. For any nonzero mending cost `C`, payments `s j * C` do not
add up to `C`. -/
theorem payer_share_NEGATIVE {s : I → ℝ} {C : ℝ} (hC : C ≠ 0)
    (hs : ∑ j, s j ≠ 1) : ∑ j, s j * C ≠ C := by
  rw [← sum_mul]
  intro h
  exact hs (mul_right_cancel₀ hC (by rw [h, one_mul]))

end Node

/-! ## No last date -/

section Loop

universe u

variable {S : Type u} {κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  [DecidableEq J] [Fintype S]

/-- **Mending joined to many goods, with no last date (PROVED).** Take a network
of sectors, for each sector a part of what it makes that mends its stock, and the
core's conditions. There is an equilibrium with no last date and a number `s < 1`,
found before any goods are named, such that for any productive goods and any
tastes that lean enough: at every node the goods balance good by good at their
prices, each household has the best basket for its tastes, each stock rolls on
less its own wear plus its mending and its new capital, and plans and votes stand
in baskets. The mending is received by the sector's stock in the sector account;
it is not a term in the goods balance, and `mend_on_top_NEGATIVE` and
`mend_receiver_iff` name what such a term would have to displace. -/
theorem mend_goods_loop [Nonempty G] [DecidableEq S] [Nonempty S] [Nonempty I] {N : Net G}
    (r : NetReg N) (hl : ∀ g, 0 < lam N g) {ν : G → ℝ} (hν0 : ∀ g, 0 ≤ ν g)
    (hν : ∀ g, ν g < 1) {D : VData I κ J}
    {e : S → Disturbance} {x0 : InstitutionalState} {f : LevyRule S} {P : List S → S → ℝ}
    {u lbar : ℝ} {k : ℕ} (b : VoteBase D lbar) (hc : D.thi * lbar < sα N)
    (hw : (1 - D.tlo) * lbar < sω N)
    (hj : ∀ j, 0 < D.ℓ j ∨ D.P.β j * (1 - D.P.δ) ^ (1 - D.σ j) < 1) (hu : 0 ≤ u)
    (hx0 : InstitutionalViability x0) (hP : ∀ h s, 0 < P h s) (hP1 : ∀ h, ∑ s, P h s = 1)
    (hlev : ∀ n : IHist S, (levyAt e x0 f (ihl n) : ℝ) * u ≤ lbar)
    (hrow : ∀ n, row (itree S) (fun n => switchAt e x0 f (ihl n)) n ≤ k) :
    ∃ (s m0 M cT ch : ℝ) (z : Plan (IHist S)) (a : I → IHist S → ℝ),
      0 ≤ s ∧ s < 1 ∧ 0 < m0 ∧ 0 < cT ∧
      SectorLoop (worn N ν) e x0 f P D u cT z a ∧
      (∀ n, m0 ≤ z n 0 ∧ z n 0 ≤ M) ∧ (∀ n, cT ≤ z n 1 ∧ z n 1 ≤ ch) ∧
      ∀ (Q : Goods G I), GoodsReg Q → Mix s Q →
        (∀ n, MendGoodsNode Q N ν
          (voteOn (itree S) ihl e x0 f P (netD (worn N ν) D) u fun _ => cT) z a n) ∧
        BasketEq Q (onTree e x0 f P (netD (worn N ν) D) u) cT z a := by
  obtain ⟨m0, M, cT, ch, z, a, hm0, hcT, hloop, hwear, hband, hcap⟩ :=
    wear_loop r hl hν b hc hw hj hu hx0 hP hP1 hlev hrow
  have hb : VoteBase (netD (worn N ν) D) lbar :=
    net_base (worn_reg r hν) hl b hc hw
  have hok := onTree_ok (D := netD (worn N ν) D) hu hP hP1 hlev hrow
  obtain ⟨s, hs0, hs1, hs⟩ := CoreGoods.lean_part
    (W := onTree e x0 f P (netD (worn N ν) D) u) hb rfl (fun _ _ _ => rfl) hm0 hcT
  refine ⟨s, m0, M, cT, ch, z, a, hs0, hs1, hm0, hcT, hloop, hband, hcap,
    fun Q rq hmix => ⟨fun n => ?_, ?_⟩⟩
  · obtain ⟨he, hshrink⟩ := hs z a
      (fun n => ⟨hok.lam_nonneg n, hok.lam_le n⟩) hband (fun n => (hcap n).1)
      hloop.loop.votes.split_mem (fun n => (hloop.loop.chain n).1) n
    exact ⟨CoreGoods.goods_node rq hb rfl (hloop.loop.chain n).1 (hok.lam_nonneg n)
        hmix he hshrink,
      hwear n, fun g => mendPhys_nonneg hν0 hν n g⟩
  · exact CoreGoods.basket_eq rq hb hok.pr_pos hloop.loop.votes

end Loop

/-! ## Witness -/

section Witness

open CompleteLoopTreeRangeWitness CompleteLoopVoteTreeWitness CompleteLoopCapitalRange

/-- **Witness (PROVED).** The yearly economy with two sectors, two goods that use
each other, and two households with unlike tastes. Only the second sector's use
wears its stock: a fifth of what it makes mends it, a positive amount of its own
good priced at one. At every node the goods balance, the baskets are best, each
stock rolls on with its own wear and mending, and the second stock wears faster
than the first, whatever the shocks. -/
theorem mend_goods_witness : ∃ (s cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
    let V := voteOn (itree Bool) ihl shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
      fun _ => cT
    0 ≤ s ∧ s < 1 ∧
    SectorLoop (worn twoN useW) shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000) cT z a ∧
    GoodsReg (twoG s ![1, 1 / 2]) ∧ Mix s (twoG s ![1, 1 / 2]) ∧
    (twoG s ![1, 1 / 2]).θ 0 ≠ (twoG s ![1, 1 / 2]).θ 1 ∧
    (∀ n, MendGoodsNode (twoG s ![1, 1 / 2]) twoN useW V z a n) ∧
    BasketEq (twoG s ![1, 1 / 2])
      (onTree shock canonicalInstitutionalState (tightRule canonicalInstitutionalState) cutP
        (netD (worn twoN useW) ownD) (1 / 10000)) cT z a ∧
    ∀ n, rate twoN useW V z n 0 = 2 / 25 ∧ 2 / 25 < rate twoN useW V z n 1 ∧
      0 < mendPhys twoN useW V z n 1 ∧ mend twoN useW V z n 1 = yN V plain z n / 16 ∧
      mendCost (twoG s ![1, 1 / 2]) twoN useW V z n 1 = mendPhys twoN useW V z n 1 := by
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
  obtain ⟨rq, hmix⟩ := twoG_reg hs0 hs1 (t := ![1, 1 / 2])
    (fun j => by fin_cases j <;> norm_num)
  obtain ⟨hmend, hbasket⟩ := hgoods (twoG s ![1, 1 / 2]) rq hmix
  have hb := net_base (worn_reg twoN_reg useW_lt) twoN_pos ownD_base
    (by show _ < sα twoN; rw [h1]; norm_num [ownD, yearD])
    (by show _ < sω twoN; rw [h2]; norm_num [ownD, yearD])
  refine ⟨s, cT, z, a, hs0, hs1, hloop, rq, hmix, fun he => ?_, hmend, hbasket, fun n => ?_⟩
  · have := congrFun he 1
    change (1 - s) * 1 = (1 - s) * (1 / 2) at this
    linarith
  · set V := voteOn (itree Bool) ihl shock canonicalInstitutionalState
      (tightRule canonicalInstitutionalState) cutP (netD (worn twoN useW) ownD) (1 / 10000)
      fun _ => cT
    have hK := (hloop.loop.chain n).1.owned.1
    have hY : 0 < yN V plain z n := hb.mreg.Y_pos (hloop.loop.chain n).1.room hK
    have hδ : ownD.P.δ = 2 / 25 := by norm_num [ownD, yearD, scarceP, ordP]
    refine ⟨?_, ?_, mendPhys_pos (by norm_num [useW]) (useW_lt 1) n, ?_, ?_⟩
    · rw [rate_eq twoN_reg useW_lt twoN_pos hK]
      show ownD.P.δ + (0 : ℝ) / (1 - 0) * _ * _ = _
      rw [hδ]; ring
    · rw [rate_eq twoN_reg useW_lt twoN_pos hK, h1]
      show _ < ownD.P.δ + (1 / 5 : ℝ) / (1 - 1 / 5) * (3 / 8 / (1 / 2)) * _
      rw [hδ]
      exact lt_add_of_pos_right _ (mul_pos (by norm_num) (div_pos hY hK))
    · have hv := mend_value (N := twoN) (ν := useW) (V := V) (z := z) n 1
      rw [twoN_lam] at hv
      have h1 : useW 1 = 1 / 5 := by norm_num [useW]
      have h2 : (![1, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4 := by simp
      rw [h1, h2] at hv
      rw [hv]; ring
    · unfold mendCost
      rw [twoG_price]
      simp

end Witness

end CoreGoodsMend

#print axioms CoreGoodsMend.mendPhys_nonneg
#print axioms CoreGoodsMend.mendPhys_pos
#print axioms CoreGoodsMend.mend_value
#print axioms CoreGoodsMend.mend_goods_node
#print axioms CoreGoodsMend.hit_goods_node
#print axioms CoreGoodsMend.finalUse_value
#print axioms CoreGoodsMend.mend_on_top_value
#print axioms CoreGoodsMend.mend_on_top_NEGATIVE
#print axioms CoreGoodsMend.mend_receiver_iff
#print axioms CoreGoodsMend.mend_named_final_use
#print axioms CoreGoodsMend.claim_share_sum
#print axioms CoreGoodsMend.mend_payer_shares
#print axioms CoreGoodsMend.mendCost_payer_shares
#print axioms CoreGoodsMend.payer_share_NEGATIVE
#print axioms CoreGoodsMend.mend_goods_loop
#print axioms CoreGoodsMend.mend_goods_witness
