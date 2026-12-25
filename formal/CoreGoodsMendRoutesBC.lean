/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoodsMend

/-!
# Which named use gives way for the mending? Routes B and C

`CoreGoodsMend` left this OPEN at the old prices: `mend_receiver_iff` says a
named final use worth exactly `∑ g, mendCost Q N ν V z n g` must give way, and
`mend_on_top_NEGATIVE` says the mending cannot be added on top.
`CoreGoodsMendDisplaced` (route A) changed the prices and rescaled the baskets
instead. This file proves the other two routes of the next-piece note, at the
old prices, and states exactly where each stops. Status: PARTIAL. Route B is
node accounting, not an equilibrium; route C is node accounting with the
physical stock identification OPEN.

## Route B — mending paid from eating (receiver = the stock, cost = baskets)

- `mendCutShare`, `eatCut`: the share `λ = (∑ g, mendCost … g) / (∑ j, eats … j)`
  of every household basket gives way, good by good: `eatCut g = λ * ∑ j,
  basket Q j (eats … j) g`. `eatCut_value`: what gives way is worth exactly
  the mending's cost at the goods' prices, so `mend_receiver_iff` is met with
  `r = eatCut` (`mend_from_eating`): gross output for
  `finalUse - eatCut + mendPhys` balances good by good with `mendPhys` named
  as the receiver, and value added is still output. `eatCut_decomp` names the
  remainder: each household's basket at the reduced spending
  `(1 - λ) * eats … j`, capital, compute and administration unchanged.
- `reduced_basket_best`: the reduced basket is still the best basket *for the
  reduced spending* (`CoreGoods.basket_ok`, `CoreGoods.basket_best` reused).
- `eatCut_borne_sum`: household `j` bears `λ * eats … j` of the cut, and the
  borne cuts add up to the whole mending cost.

## Route B NEGATIVE

- `reduced_basket_not_best_NEGATIVE`: drop the fall in spending. At the old
  spending `eats … j` the reduced basket is strictly worse than the old
  basket whenever `0 < λ ≤ 1` and `0 < eats … j`. So route B is **not** an
  equilibrium at the old `(z, a)`: `eats` is derived from the plan and claims
  (`cons + work`), and cutting it changes the equilibrium. No theorem here
  finds the new `(z, a)`, the new `BasketEq`, or the votes at reduced eating.
  That equilibrium theorem is **OPEN**, and it is the whole of route B beyond
  this accounting.
- `mendCutShare_gt_one_NEGATIVE`: drop `∑ mendCost ≤ ∑ eats`. Then `λ > 1`:
  eating alone cannot pay, and the remaining spending `(1 - λ) * ∑ eats` is
  negative. Nothing in `mend_goods_loop` bounds the mending cost by total
  eating, so `λ ≤ 1` is an extra condition, not a derived fact. **OPEN**
  whether it holds at the yearly witness numbers (total eating there is not
  computed in `mend_goods_witness`).

## Route C — damage good delivered to the damaged stock

- `hitPhys V z x Q n g = loss V z x n g / CoreGoods.price Q g`: the physical
  amount of good `g` delivered to stock `g`. `hitPhys_value`: at the goods'
  prices it costs exactly `loss … g`, sector by sector and in total.
- `admDamage V z x Q n g = Q.adm g * ∑ i, loss V z x n i`: the damage part of
  what the administration basket receives in `hit_goods_node`. Note the
  correction to the next-piece note: the amount removed is `adm * ∑ loss`,
  not `adm * (∑ loss / Y)` — the administration term in `finalUse` is
  `adm g * (V.lam n * Y)` with `V.lam n = L + ∑ x` and `∑ loss = (∑ x) * Y`,
  so the damage part is `adm g * ∑ loss`, worth `∑ loss` by `adm_one`
  (`admDamage_value`).
- `hit_delivered`, `hit_goods_delivered_node`: replace that part by
  `hitPhys`. Final use becomes baskets, capital, compute, administration for
  the institution's levy `L` only, and `hitPhys` named good by good as the
  receiver (`hit_decomp`, separate); gross output balances (`hit_delivered`)
  and value added is still output (`hit_receiver_iff`, the same receiver shape as
  `mend_receiver_iff`, proved from `CoreGoods.gross_ok` and
  `CoreGoodsMend.finalUse_value`). Who pays is unchanged: `HitNode.paid`,
  the levy split and `V.lam n` are untouched, reused from `hit_goods_node`.

## Route C NEGATIVE

- `hit_on_top_NEGATIVE`: drop the removal of the administration part. The
  damage good added on top makes value added differ from output; the excess
  in the proof is exactly `∑ loss`.
- `twoG_admDamage_ne_hitPhys_NEGATIVE`: the replacement is not cosmetic. In
  the two-goods witness (`adm = ![1/2, 1/2]`, prices `1`), damage only to the
  second stock gives `hitPhys 0 = 0` but `admDamage 0 = (1/2) * ∑ loss > 0`:
  equal worth, unlike goods. The administration basket was never the mending
  good; route C changes the physical composition of final use.

## Limits / OPEN

- **Route B equilibrium OPEN** (above): a new `(z, a)` with eating reduced by
  the mending cost at every node, `BasketEq` and votes at the reduced
  baskets, and the `Mix`/`final_nonneg` shrink condition rechecked at reduced
  `∑ eats` (it gets stricter: `(1 - δ) * kN - z n 0 ≤ s * ∑ eats` with a
  smaller right side). Also who bears the cut (`λ * eats j`, proportional to
  eating) need not be who pays by claim share
  (`CoreGoodsMend.mendCost_payer_shares`, proportional to claims); making the
  two coincide is a further condition, not proved here.
- **Route C physical stock roll OPEN**: `HitNode.roll` restores the stock in
  units of the final good by cancellation (`- loss + (loss + newCap)`).
  `hitPhys` is in units of good `g` and is proved equal in *worth* to the
  loss; no theorem here identifies the delivered good with the stock's own
  units (`CoreSectors` fixed parts `pK` against `CoreGoods.part`), the same
  identification left OPEN in routes A and in `CoreGoodsMend`. Whether
  administration produced from a smaller basket still administers, and
  whether the vote on the levy split is unchanged when the damage part
  arrives as goods rather than as administration, are also **OPEN**: the
  accounting here leaves `L`, the split and `pays` untouched by construction,
  which is an assumption of the route, not a derived equilibrium fact.
- Nonnegativity of the new final use is a named hypothesis (`hd'`) in the
  main theorems, with sufficient conditions proved
  (`eatCut_final_nonneg`, `hit_final_nonneg`): the capital term
  `cap g * (z n 0 - (1 - δ) * kN …)` can be negative, so `hd'` does not
  follow from `0 ≤ finalUse` alone.
- The limits of `CoreWear`, `CoreHits` and `CoreGoods` stay.
-/

namespace CoreGoodsMendRoutesBC

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreJointTuple
open CoreSectors (Net NetReg lam sα sω sγ netD net_base SectorLoop claim stock
  twoN twoN_reg twoN_pos twoN_parts twoN_lam ownD ownD_base)
open CoreGoods (Goods GoodsReg Mix GoodsNode BasketEq finalUse gross basket comp worth
  twoG twoG_reg twoG_price)
open CoreWear (worn mend rate WearNode wear_node wear_loop worn_reg useW useW_lt rate_eq)
open CoreHits (loss pays HitNode hit_node)
open CoreGoodsMend (mendPhys mendCost MendGoodsNode mend_goods_node hit_goods_node
  mend_named_final_use mend_receiver_iff finalUse_value mendCost_payer_shares)

variable {G : Type*} [Fintype G] [DecidableEq G] {I : Type*}

section Node

variable {Nd κ J : Type*} [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
variable (N : Net G) (ν : G → ℝ) (V : VTree Nd I κ J) (z : Plan Nd) (a : I → Nd → ℝ)

/-! ## Route B: mending paid from eating -/

/-- **The share of eating that pays for the mending**: total mending cost at
the goods' prices over total eating. Route B needs this share to be at most
one; nothing in the loop yet proves that. -/
noncomputable def mendCutShare (Q : Goods G I) (n : Nd) : ℝ :=
  (∑ g, mendCost Q N ν V z n g) / (∑ j, eats V z a j n)

/-- **What gives way, good by good**: that share of every household basket. -/
noncomputable def eatCut (Q : Goods G I) (n : Nd) (g : G) : ℝ :=
  mendCutShare N ν V z a Q n * ∑ j, basket Q j (eats V z a j n) g

variable {N ν V z a}

/-- **The baskets together are worth total eating (PROVED)**, from
`GoodsNode.basket`, not reproved. -/
theorem basket_value_sum {Q : Goods G I} {n : Nd} (hG : GoodsNode Q V z a n) :
    ∑ g, CoreGoods.price Q g * ∑ j, basket Q j (eats V z a j n) g
      = ∑ j, eats V z a j n := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (hG.basket j).1

/-- **What gives way is worth exactly the mending (PROVED).** This is the
condition `mend_receiver_iff` asks of the named use `r`, met by `r = eatCut`
whenever total eating is nonzero. -/
theorem eatCut_value {Q : Goods G I} {n : Nd} (hG : GoodsNode Q V z a n)
    (hE : (∑ j, eats V z a j n) ≠ 0) :
    ∑ g, CoreGoods.price Q g * eatCut N ν V z a Q n g
      = ∑ g, mendCost Q N ν V z n g := by
  unfold eatCut mendCutShare
  have h1 : ∑ g, CoreGoods.price Q g
        * ((∑ g, mendCost Q N ν V z n g) / (∑ j, eats V z a j n)
          * ∑ j, basket Q j (eats V z a j n) g)
      = (∑ g, mendCost Q N ν V z n g) / (∑ j, eats V z a j n)
        * ∑ g, CoreGoods.price Q g * ∑ j, basket Q j (eats V z a j n) g := by
    rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
  rw [h1, basket_value_sum hG]
  exact div_mul_cancel₀ _ hE

/-- **A basket at scaled spending is the scaled basket (PROVED).** -/
theorem basket_scale (Q : Goods G I) (j : I) (c e : ℝ) (g : G) :
    basket Q j (c * e) g = c * basket Q j e g := by
  unfold basket; ring

/-- **What remains, named (PROVED).** Final use with the eating cut removed
and the mending named as receiver is: each household's basket at reduced
spending `(1 - λ) * eats … j`, capital, compute and administration unchanged,
and `mendPhys` delivered to the stocks. -/
theorem eatCut_decomp (Q : Goods G I) (n : Nd) (g : G) :
    finalUse Q V z a n g - eatCut N ν V z a Q n g + mendPhys N ν V z n g
      = ∑ j, basket Q j ((1 - mendCutShare N ν V z a Q n) * eats V z a j n) g
        + Q.cap g * (z n 0 - (1 - V.P.δ) * kN V plain z n)
        + Q.chip g * iN V plain z n + Q.run g * (V.prod.uc * used V z n)
        + Q.adm g * (V.lam n * yN V plain z n) + mendPhys N ν V z n g := by
  have hsum : ∑ j, basket Q j ((1 - mendCutShare N ν V z a Q n) * eats V z a j n) g
      = (1 - mendCutShare N ν V z a Q n) * ∑ j, basket Q j (eats V z a j n) g := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => basket_scale Q j _ _ g
  unfold finalUse eatCut
  rw [hsum]; ring

/-- **Route B accounting at a node (PROVED, conditional on `hd'`).** Gross
output for the final use with eating cut by `eatCut` and the mending named
balances good by good, value added is still output, and the remainder is
named by `eatCut_decomp`. Reuses `mend_named_final_use` and `eatCut_value`;
no equilibrium at the reduced eating is claimed. -/
theorem mend_from_eating {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) (hE : (∑ j, eats V z a j n) ≠ 0)
    (hd' : ∀ g, 0 ≤ finalUse Q V z a n g - eatCut N ν V z a Q n g
      + mendPhys N ν V z n g) :
    (∀ g, gross Q (fun g => finalUse Q V z a n g - eatCut N ν V z a Q n g
            + mendPhys N ν V z n g) g
          = ∑ h, Q.A g h * gross Q (fun g => finalUse Q V z a n g
              - eatCut N ν V z a Q n g + mendPhys N ν V z n g) h
            + (finalUse Q V z a n g - eatCut N ν V z a Q n g
              + mendPhys N ν V z n g))
      ∧ ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
            - eatCut N ν V z a Q n g + mendPhys N ν V z n g) h
          = yN V plain z n
      ∧ ∑ g, CoreGoods.price Q g * eatCut N ν V z a Q n g
          = ∑ g, mendCost Q N ν V z n g := by
  obtain ⟨hbal, hiff⟩ := mend_named_final_use rq hG hd hY hd'
  exact ⟨hbal, hiff.2 (eatCut_value hG hE), eatCut_value hG hE⟩

/-- **The share is between none and all (PROVED)** when the mending costs no
more than total eating: `λ` is nonnegative and at most one. -/
theorem mendCutShare_mem {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (he : ∀ j, 0 ≤ eats V z a j n) (hm : ∀ g, 0 ≤ mendPhys N ν V z n g)
    (hE : 0 < ∑ j, eats V z a j n)
    (hle : ∑ g, mendCost Q N ν V z n g ≤ ∑ j, eats V z a j n) :
    0 ≤ mendCutShare N ν V z a Q n ∧ mendCutShare N ν V z a Q n ≤ 1 := by
  have hcost : 0 ≤ ∑ g, mendCost Q N ν V z n g :=
    sum_nonneg fun g _ => mul_nonneg (CoreGoods.price_pos rq g).le (hm g)
  unfold mendCutShare
  exact ⟨div_nonneg hcost hE.le, (div_le_one hE).2 hle⟩

/-- **NEGATIVE: eating alone cannot pay more than eating (PROVED).** Drop
`∑ mendCost ≤ ∑ eats`: then `λ > 1` and remaining spending is negative.
Route B needs that bound as an extra condition; the loop does not give it. -/
theorem mendCutShare_gt_one_NEGATIVE {Q : Goods G I} {n : Nd}
    (hE : 0 < ∑ j, eats V z a j n)
    (hgt : ∑ j, eats V z a j n < ∑ g, mendCost Q N ν V z n g) :
    1 < mendCutShare N ν V z a Q n
      ∧ (1 - mendCutShare N ν V z a Q n) * (∑ j, eats V z a j n) < 0 := by
  have h1 : 1 < mendCutShare N ν V z a Q n := by
    unfold mendCutShare; exact (one_lt_div hE).2 hgt
  exact ⟨h1, mul_neg_of_neg_of_pos (by linarith) hE⟩

/-- **The cut never exceeds the baskets (PROVED)** when `0 ≤ λ ≤ 1` and
eating is nonnegative, good by good. -/
theorem eatCut_le_baskets {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (he : ∀ j, 0 ≤ eats V z a j n)
    (hλ : 0 ≤ mendCutShare N ν V z a Q n ∧ mendCutShare N ν V z a Q n ≤ 1) (g : G) :
    0 ≤ eatCut N ν V z a Q n g
      ∧ eatCut N ν V z a Q n g ≤ ∑ j, basket Q j (eats V z a j n) g := by
  have hB : 0 ≤ ∑ j, basket Q j (eats V z a j n) g :=
    sum_nonneg fun j _ => (CoreGoods.basket_ok rq j (he j)).1 g
  unfold eatCut
  exact ⟨mul_nonneg hλ.1 hB,
    by nth_rewrite 2 [← one_mul (∑ j, basket Q j (eats V z a j n) g)]
       exact mul_le_mul_of_nonneg_right hλ.2 hB⟩

/-- **Sufficient condition for the new final use to be nonnegative
(PROVED)**: `0 ≤ λ ≤ 1`, eating and mending nonnegative, and the capital,
compute and administration terms nonnegative. Without the capital term's
sign, `hd'` does not follow from `0 ≤ finalUse`. -/
theorem eatCut_final_nonneg {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (he : ∀ j, 0 ≤ eats V z a j n) (hm : ∀ g, 0 ≤ mendPhys N ν V z n g)
    (hλ : 0 ≤ mendCutShare N ν V z a Q n ∧ mendCutShare N ν V z a Q n ≤ 1)
    (hcap : ∀ g, 0 ≤ Q.cap g * (z n 0 - (1 - V.P.δ) * kN V plain z n))
    (hi : 0 ≤ iN V plain z n) (hu : 0 ≤ V.prod.uc * used V z n)
    (hlam : 0 ≤ V.lam n * yN V plain z n) (g : G) :
    0 ≤ finalUse Q V z a n g - eatCut N ν V z a Q n g + mendPhys N ν V z n g := by
  rw [eatCut_decomp]
  have hred : ∀ j, 0 ≤ basket Q j
      ((1 - mendCutShare N ν V z a Q n) * eats V z a j n) g :=
    fun j => (CoreGoods.basket_ok rq j
      (mul_nonneg (by linarith [hλ.2]) (he j))).1 g
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (sum_nonneg fun j _ => hred j) (hcap g))
    (mul_nonneg (rq.chip_nonneg g) hi)) (mul_nonneg (rq.run_nonneg g) hu))
    (mul_nonneg (rq.adm_nonneg g) hlam)) (hm g)

/-- **The reduced basket is best for the reduced spending (PROVED)**,
reusing `CoreGoods.basket_ok` and `CoreGoods.basket_best`: it costs exactly
`(1 - λ) * eats … j`, and no basket costing no more is worth more. -/
theorem reduced_basket_best {Q : Goods G I} (rq : GoodsReg Q) {n : Nd} (j : I)
    (he : 0 ≤ eats V z a j n) (hλ1 : mendCutShare N ν V z a Q n ≤ 1) :
    ∑ g, CoreGoods.price Q g
        * basket Q j ((1 - mendCutShare N ν V z a Q n) * eats V z a j n) g
      = (1 - mendCutShare N ν V z a Q n) * eats V z a j n
    ∧ ∀ x : G → ℝ, (∀ g, 0 ≤ x g)
        → ∑ g, CoreGoods.price Q g * x g
            ≤ (1 - mendCutShare N ν V z a Q n) * eats V z a j n
        → comp (Q.θ j) x
            ≤ comp (Q.θ j)
              (basket Q j ((1 - mendCutShare N ν V z a Q n) * eats V z a j n)) := by
  have hred : 0 ≤ (1 - mendCutShare N ν V z a Q n) * eats V z a j n :=
    mul_nonneg (by linarith) he
  obtain ⟨-, hcost, hcomp⟩ := CoreGoods.basket_ok rq j hred
  exact ⟨hcost, fun x hx hle => by
    rw [hcomp]; exact CoreGoods.basket_best rq j hx hle⟩

/-- **NEGATIVE: the reduced basket is not best at the old spending
(PROVED).** Drop the fall in eating: if `0 < λ` and household `j` eats a
positive amount, its reduced basket is strictly worse than the basket its
old spending buys. So route B cannot keep the old `(z, a)`; the equilibrium
with eating cut is a new theorem, OPEN. -/
theorem reduced_basket_not_best_NEGATIVE {Q : Goods G I} (rq : GoodsReg Q)
    {n : Nd} (j : I) (he : 0 < eats V z a j n)
    (hλ0 : 0 < mendCutShare N ν V z a Q n)
    (hλ1 : mendCutShare N ν V z a Q n ≤ 1) :
    comp (Q.θ j)
        (basket Q j ((1 - mendCutShare N ν V z a Q n) * eats V z a j n))
      < comp (Q.θ j) (basket Q j (eats V z a j n)) := by
  have hred : 0 ≤ (1 - mendCutShare N ν V z a Q n) * eats V z a j n :=
    mul_nonneg (by linarith) he.le
  rw [(CoreGoods.basket_ok rq j hred).2.2, (CoreGoods.basket_ok rq j he.le).2.2]
  exact mul_lt_mul_of_pos_left (by nlinarith [hλ0, he]) (CoreGoods.worth_pos rq j)

/-- **Who bears the cut, and that it adds up (PROVED).** Household `j` bears
`λ * eats … j` — proportional to eating, not to claims; compare
`mendCost_payer_shares`. The borne cuts sum to the whole mending cost. -/
theorem eatCut_borne_sum {Q : Goods G I} {n : Nd}
    (hE : (∑ j, eats V z a j n) ≠ 0) :
    ∑ j, mendCutShare N ν V z a Q n * eats V z a j n
      = ∑ g, mendCost Q N ν V z n g := by
  rw [← mul_sum]
  unfold mendCutShare
  exact div_mul_cancel₀ _ hE

/-- **Route B witness package, conditional (PROVED as stated).** At a node
where total eating exceeds the mending cost and some mending is positive,
the share is strictly between none and all, the accounting of
`mend_from_eating` holds, and every household eating a positive amount has a
strictly worse basket than at its old spending. The conditions are the
point: no existing loop theorem supplies them at every node. -/
theorem mend_from_eating_witness {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) (he : ∀ j, 0 ≤ eats V z a j n)
    (hm : ∀ g, 0 ≤ mendPhys N ν V z n g)
    (hE : 0 < ∑ j, eats V z a j n)
    (hlt : ∑ g, mendCost Q N ν V z n g < ∑ j, eats V z a j n)
    (hpos : 0 < ∑ g, mendCost Q N ν V z n g)
    (hd' : ∀ g, 0 ≤ finalUse Q V z a n g - eatCut N ν V z a Q n g
      + mendPhys N ν V z n g) :
    0 < mendCutShare N ν V z a Q n ∧ mendCutShare N ν V z a Q n < 1
      ∧ ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
            - eatCut N ν V z a Q n g + mendPhys N ν V z n g) h
          = yN V plain z n
      ∧ ∀ j, 0 < eats V z a j n →
          comp (Q.θ j)
              (basket Q j ((1 - mendCutShare N ν V z a Q n) * eats V z a j n))
            < comp (Q.θ j) (basket Q j (eats V z a j n)) := by
  have hλ0 : 0 < mendCutShare N ν V z a Q n := by
    unfold mendCutShare; exact div_pos hpos hE
  have hλ1 : mendCutShare N ν V z a Q n < 1 := by
    unfold mendCutShare; exact (div_lt_one hE).2 hlt
  exact ⟨hλ0, hλ1, (mend_from_eating rq hG hd hY hE.ne' hd').2.1,
    fun j hj => reduced_basket_not_best_NEGATIVE rq j hj hλ0 hλ1.le⟩

/-! ## Route C: damage good delivered to the damaged stock -/

variable (x : G → ℝ) (L : ℝ) (V : VTree Nd I κ J) (z : Plan Nd)

/-- **The damage good delivered to stock `g`**, in units of good `g`: the
loss divided by its price, so at the goods' prices it costs the loss. -/
noncomputable def hitPhys (Q : Goods G I) (n : Nd) (g : G) : ℝ :=
  loss V z x n g / CoreGoods.price Q g

/-- **The damage part of what administration receives**, good by good:
`adm g * ∑ loss`. (Not `adm g * (∑ loss / Y)`; see the header.) -/
noncomputable def admDamage (Q : Goods G I) (n : Nd) (g : G) : ℝ :=
  Q.adm g * ∑ i, loss V z x n i

variable {V z x L}

/-- **The delivered good costs the loss, sector by sector (PROVED).** -/
theorem hitPhys_value {Q : Goods G I} (rq : GoodsReg Q) (n : Nd) :
    (∀ g, CoreGoods.price Q g * hitPhys V z x Q n g = loss V z x n g)
      ∧ ∑ g, CoreGoods.price Q g * hitPhys V z x Q n g
          = ∑ g, loss V z x n g := by
  have h : ∀ g, CoreGoods.price Q g * hitPhys V z x Q n g = loss V z x n g :=
    fun g => by
      unfold hitPhys
      exact mul_div_cancel₀ _ (CoreGoods.price_pos rq g).ne'
  exact ⟨h, sum_congr rfl fun g _ => h g⟩

/-- **The delivered good is never negative (PROVED)** where the loss is not. -/
theorem hitPhys_nonneg {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hloss : ∀ g, 0 ≤ loss V z x n g) (g : G) :
    0 ≤ hitPhys V z x Q n g :=
  div_nonneg (hloss g) (CoreGoods.price_pos rq g).le

/-- **What administration gives way is worth the whole loss (PROVED)**,
by `adm_one`. -/
theorem admDamage_value {Q : Goods G I} (rq : GoodsReg Q) (n : Nd) :
    ∑ g, CoreGoods.price Q g * admDamage V z x Q n g
      = ∑ g, loss V z x n g := by
  unfold admDamage
  have h1 : ∑ g, CoreGoods.price Q g * (Q.adm g * ∑ i, loss V z x n i)
      = (∑ g, CoreGoods.price Q g * Q.adm g) * ∑ i, loss V z x n i := by
    rw [sum_mul]; exact sum_congr rfl fun g _ => by ring
  rw [h1, rq.adm_one, one_mul]

/-- **What remains, named (PROVED).** Final use with the damage part of
administration removed and the damage good named as receiver is: baskets,
capital, compute, administration for the institution's levy `L` only, and
`hitPhys` delivered to the damaged stocks. -/
theorem hit_decomp {Q : Goods G I} {n : Nd}
    (hL : V.lam n = L + ∑ g, x g) (g : G) :
    finalUse Q V z a n g - admDamage V z x Q n g + hitPhys V z x Q n g
      = ∑ j, basket Q j (eats V z a j n) g
        + Q.cap g * (z n 0 - (1 - V.P.δ) * kN V plain z n)
        + Q.chip g * iN V plain z n + Q.run g * (V.prod.uc * used V z n)
        + Q.adm g * (L * yN V plain z n) + hitPhys V z x Q n g := by
  have hloss : ∑ i, loss V z x n i = (∑ i, x i) * yN V plain z n := by
    unfold loss; rw [sum_mul]
  unfold finalUse admDamage
  rw [hL, hloss]; ring

/-- **The exact receiver for damage (PROVED).** Put `hitPhys` into final use
and let a named vector `r` give way: value added is output if and only if
`r` is worth exactly the whole loss. Same shape as `mend_receiver_iff`,
proved from `CoreGoods.gross_ok` and `finalUse_value`, not reproved from
scratch. -/
theorem hit_receiver_iff {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) {r : G → ℝ}
    (hd' : ∀ g, 0 ≤ finalUse Q V z a n g - r g + hitPhys V z x Q n g) :
    (∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g - r g
        + hitPhys V z x Q n g) h = yN V plain z n)
      ↔ ∑ g, CoreGoods.price Q g * r g = ∑ g, loss V z x n g := by
  have h1 := (CoreGoods.gross_ok rq hd').2.2
  have e : ∑ g, CoreGoods.price Q g
        * (finalUse Q V z a n g - r g + hitPhys V z x Q n g)
      = yN V plain z n - ∑ g, CoreGoods.price Q g * r g
        + ∑ g, loss V z x n g := by
    have e1 : ∀ g, CoreGoods.price Q g
          * (finalUse Q V z a n g - r g + hitPhys V z x Q n g)
        = CoreGoods.price Q g * finalUse Q V z a n g
          - CoreGoods.price Q g * r g + loss V z x n g :=
      fun g => by rw [mul_add, mul_sub, (hitPhys_value rq n).1 g]
    simp only [e1]
    rw [sum_add_distrib, sum_sub_distrib, finalUse_value rq hG hd hY]
  rw [h1, e]
  constructor <;> intro h <;> linarith

/-- **Route C accounting at a node (PROVED, conditional on `hd'`).** Gross
output with the damage part of administration replaced by the delivered
good balances good by good, value added is still output, administration now
receives only the institution's levy in the decomposition, and the delivered
good costs exactly the loss. -/
theorem hit_delivered {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0)
    (hd' : ∀ g, 0 ≤ finalUse Q V z a n g - admDamage V z x Q n g
      + hitPhys V z x Q n g) :
    (∀ g, gross Q (fun g => finalUse Q V z a n g - admDamage V z x Q n g
            + hitPhys V z x Q n g) g
          = ∑ h, Q.A g h * gross Q (fun g => finalUse Q V z a n g
              - admDamage V z x Q n g + hitPhys V z x Q n g) h
            + (finalUse Q V z a n g - admDamage V z x Q n g
              + hitPhys V z x Q n g))
      ∧ ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
            - admDamage V z x Q n g + hitPhys V z x Q n g) h
          = yN V plain z n
      ∧ ∑ g, CoreGoods.price Q g * hitPhys V z x Q n g
          = ∑ g, loss V z x n g := by
  exact ⟨(CoreGoods.gross_ok rq hd').2.1,
    (hit_receiver_iff rq hG hd hY hd').2 (admDamage_value rq n),
    (hitPhys_value rq n).2⟩

/-- **Sufficient condition for the new final use to be nonnegative
(PROVED)**: eating, loss and the capital, compute and levy terms
nonnegative. -/
theorem hit_final_nonneg {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hL : V.lam n = L + ∑ g, x g) (he : ∀ j, 0 ≤ eats V z a j n)
    (hloss : ∀ g, 0 ≤ loss V z x n g)
    (hcap : ∀ g, 0 ≤ Q.cap g * (z n 0 - (1 - V.P.δ) * kN V plain z n))
    (hi : 0 ≤ iN V plain z n) (hu : 0 ≤ V.prod.uc * used V z n)
    (hlev : 0 ≤ L * yN V plain z n) (g : G) :
    0 ≤ finalUse Q V z a n g - admDamage V z x Q n g + hitPhys V z x Q n g := by
  rw [hit_decomp hL]
  have hB : 0 ≤ ∑ j, basket Q j (eats V z a j n) g :=
    sum_nonneg fun j _ => (CoreGoods.basket_ok rq j (he j)).1 g
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg hB (hcap g))
    (mul_nonneg (rq.chip_nonneg g) hi)) (mul_nonneg (rq.run_nonneg g) hu))
    (mul_nonneg (rq.adm_nonneg g) hlev)) (hitPhys_nonneg rq hloss g)

/-- **Administration gives way no more than it receives (PROVED)** when the
institution's levy part is nonnegative, good by good. -/
theorem admDamage_le_admReceipt {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hL : V.lam n = L + ∑ g, x g) (hlev : 0 ≤ L * yN V plain z n) (g : G) :
    admDamage V z x Q n g ≤ Q.adm g * (V.lam n * yN V plain z n) := by
  have hloss : ∑ i, loss V z x n i = (∑ i, x i) * yN V plain z n := by
    unfold loss; rw [sum_mul]
  unfold admDamage
  rw [hL]
  have : (∑ i, loss V z x n i) ≤ (L + ∑ i, x i) * yN V plain z n := by
    rw [hloss, add_mul]; linarith [hlev]
  exact mul_le_mul_of_nonneg_left this (rq.adm_nonneg g)

/-- **NEGATIVE: no free receiver for damage either (PROVED).** Drop the
removal of the administration part: the delivered good added on top raises
value added past output by the whole loss. -/
theorem hit_on_top_NEGATIVE {Q : Goods G I} (rq : GoodsReg Q) {n : Nd}
    (hG : GoodsNode Q V z a n) (hd : ∀ g, 0 ≤ finalUse Q V z a n g)
    (hY : yN V plain z n ≠ 0) (hloss : ∀ g, 0 ≤ loss V z x n g)
    {g : G} (hg : 0 < loss V z x n g) :
    ¬ ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
        + hitPhys V z x Q n g) h = yN V plain z n := by
  have hd' : ∀ g, 0 ≤ finalUse Q V z a n g + hitPhys V z x Q n g :=
    fun g => add_nonneg (hd g) (hitPhys_nonneg rq hloss g)
  have h1 := (CoreGoods.gross_ok rq hd').2.2
  have hsum : 0 < ∑ i, loss V z x n i :=
    sum_pos' (fun i _ => hloss i) ⟨g, mem_univ g, hg⟩
  rw [h1]
  have e : ∑ i, CoreGoods.price Q i * (finalUse Q V z a n i + hitPhys V z x Q n i)
      = yN V plain z n + ∑ i, loss V z x n i := by
    have e1 : ∀ i, CoreGoods.price Q i
          * (finalUse Q V z a n i + hitPhys V z x Q n i)
        = CoreGoods.price Q i * finalUse Q V z a n i + loss V z x n i :=
      fun i => by rw [mul_add, (hitPhys_value rq n).1 i]
    simp only [e1]
    rw [sum_add_distrib, finalUse_value rq hG hd hY]
  rw [e]
  intro h; linarith

/-- **NEGATIVE: equal worth, unlike goods (PROVED).** In the two-goods
witness, damage only to the second stock: the delivered good has none of the
first good, while the administration part removed has a positive amount of
it. Route C changes the physical composition of final use; the
administration basket was not already the mending good. -/
theorem twoG_admDamage_ne_hitPhys_NEGATIVE {s : ℝ} {t : Fin 2 → ℝ}
    {Nd' κ' J' : Type*} [Fintype κ'] [Fintype J']
    {V' : VTree Nd' (Fin 2) κ' J'} {z' : Plan Nd'} {x' : Fin 2 → ℝ} {n : Nd'}
    (hloss0 : loss V' z' x' n 0 = 0) (hsum : 0 < ∑ i, loss V' z' x' n i) :
    admDamage V' z' x' (twoG s t) n ≠ hitPhys V' z' x' (twoG s t) n := by
  intro h
  have h0 := congrFun h 0
  have hadm : admDamage V' z' x' (twoG s t) n 0
      = (1 / 2) * ∑ i, loss V' z' x' n i := by
    unfold admDamage; norm_num [twoG]
  have hhit : hitPhys V' z' x' (twoG s t) n 0 = 0 := by
    unfold hitPhys; rw [hloss0, zero_div]
  rw [hadm, hhit] at h0
  linarith [hsum]

/-- **Damage delivered at the same node (PROVED, conditional on `hd'`).**
`hit_goods_node` reused exactly — many goods, mended stocks, damage paid in
full by named people, administration receiving levy and damage together —
and beside it the route C replacement: gross output balances with `hitPhys`
named as receiver and administration reduced to the institution's levy in
`hit_decomp`, value added still output, who pays unchanged. -/
theorem hit_goods_delivered_node [Nonempty G] [DecidableEq J] {Q : Goods G I}
    {lbar s : ℝ} (r : NetReg N) (rq : GoodsReg Q) (hν0 : ∀ g, 0 ≤ ν g)
    (hν : ∀ g, ν g < 1) (hl : ∀ g, 0 < lam N g) (b : VoteBase V.toVData lbar)
    (hprod : V.prod = fixedL V.P) (hA : V.P.A = CoreSectors.lvl (worn N ν))
    (hα : V.P.α = sα N) (hγ : V.P.γ = sγ N)
    {n : Nd} (h : NodeLinks V z a n)
    (hlim : ∀ j, Limits (frame V fun j => crraUtility (V.σ j)) j (a j))
    (hlam : 0 ≤ V.lam n) (hm : Mix s Q) (he : ∀ j, 0 ≤ eats V z a j n)
    (hs : (1 - V.P.δ) * kN V plain z n - z n 0 ≤ s * ∑ j, eats V z a j n)
    (hz : z n 2 ∈ Set.Icc (V.lo n) (V.hi n)) (hx : ∀ g, 0 ≤ x g)
    (hL : V.lam n = L + ∑ g, x g)
    (hd : ∀ g, 0 ≤ finalUse Q V z a n g) (hY : yN V plain z n ≠ 0)
    (hd' : ∀ g, 0 ≤ finalUse Q V z a n g - admDamage V z x Q n g
      + hitPhys V z x Q n g) :
    MendGoodsNode Q N ν V z a n ∧ HitNode (worn N ν) V z a x L n ∧
      (∑ j, pays V z a x n j = ∑ g, loss V z x n g) ∧
      ∑ h, Q.b h * gross Q (fun g => finalUse Q V z a n g
          - admDamage V z x Q n g + hitPhys V z x Q n g) h
        = yN V plain z n ∧
      ∑ g, CoreGoods.price Q g * hitPhys V z x Q n g
        = ∑ g, loss V z x n g := by
  obtain ⟨hmend, hhit, hpaid, -⟩ :=
    hit_goods_node r rq hν0 hν hl b hprod hA hα hγ h hlim hlam hm he hs hz hx hL
  obtain ⟨-, hval, hhitval⟩ := hit_delivered rq hmend.goods hd hY hd'
  exact ⟨hmend, hhit, hpaid, hval, hhitval⟩

end Node

end CoreGoodsMendRoutesBC

#print axioms CoreGoodsMendRoutesBC.basket_value_sum
#print axioms CoreGoodsMendRoutesBC.eatCut_value
#print axioms CoreGoodsMendRoutesBC.basket_scale
#print axioms CoreGoodsMendRoutesBC.eatCut_decomp
#print axioms CoreGoodsMendRoutesBC.mend_from_eating
#print axioms CoreGoodsMendRoutesBC.mendCutShare_mem
#print axioms CoreGoodsMendRoutesBC.mendCutShare_gt_one_NEGATIVE
#print axioms CoreGoodsMendRoutesBC.eatCut_le_baskets
#print axioms CoreGoodsMendRoutesBC.eatCut_final_nonneg
#print axioms CoreGoodsMendRoutesBC.reduced_basket_best
#print axioms CoreGoodsMendRoutesBC.reduced_basket_not_best_NEGATIVE
#print axioms CoreGoodsMendRoutesBC.eatCut_borne_sum
#print axioms CoreGoodsMendRoutesBC.mend_from_eating_witness
#print axioms CoreGoodsMendRoutesBC.hitPhys_value
#print axioms CoreGoodsMendRoutesBC.hitPhys_nonneg
#print axioms CoreGoodsMendRoutesBC.admDamage_value
#print axioms CoreGoodsMendRoutesBC.hit_decomp
#print axioms CoreGoodsMendRoutesBC.hit_receiver_iff
#print axioms CoreGoodsMendRoutesBC.hit_delivered
#print axioms CoreGoodsMendRoutesBC.hit_final_nonneg
#print axioms CoreGoodsMendRoutesBC.admDamage_le_admReceipt
#print axioms CoreGoodsMendRoutesBC.hit_on_top_NEGATIVE
#print axioms CoreGoodsMendRoutesBC.twoG_admDamage_ne_hitPhys_NEGATIVE
#print axioms CoreGoodsMendRoutesBC.hit_goods_delivered_node
