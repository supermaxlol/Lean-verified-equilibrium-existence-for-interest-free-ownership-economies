/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreGoods

/-!
# The price inside the goods equilibrium: determined, not supplied

In `CoreGoods` no price list is a field of `Goods` and none is handed to
`GoodsNode`, `BasketEq` or `Mix`. The one list is `CoreGoods.price N`, built
from the input amounts `N.A` and the value added `N.b`. This file makes that
determination explicit and checks that the same determined list is the one
every part of the equilibrium uses. It proves no new equilibrium: existence
is `CoreGoods.goods_loop` / `CoreGoods.goods_witness`, reused by name.

## PROVED

- `price_determined`: under `GoodsReg N` there is exactly one nonnegative
  list `q` covering its inputs and value added,
  `q h = ∑ g, q g * N.A g h + N.b h` for every good `h`, and it is
  `CoreGoods.price N`. Existence is `CoreGoods.price_eq` and
  `CoreGoods.price_pos`; uniqueness is `HawkinsSimon.price_unique` at
  `GoodsReg.prod`, the same reuse as in the Leontief draft. So the price is
  determined by `A` and `b` inside the goods system, before any node, plan
  or vote is named, and no other list can be supplied in its place
  (`supplied_price_NEGATIVE`).
- `price_inside`: the headline. Given `GoodsReg N`, `Mix s N`, a
  `GoodsNode` at every node of the tree and `BasketEq` on the same plan
  and claims, there is a list `q` — produced in the conclusion, not
  supplied in the hypotheses — such that: `q` is the unique nonnegative
  cost-covering list and `q = CoreGoods.price N`; `Mix` holds at `q`
  (`s * (q g * N.cap g) ≤ N.θ j g`); each worth basket is worth one at
  `q` (`cap`, `chip`, `run`, `adm`); each household's basket at `q`
  costs its spending, has composite `CoreGoods.worth N j` times it, and
  no basket costing at most that at `q` beats it, with `worth` itself
  written at `q`; and at every node the `GoodsNode` basket and no-profit
  clauses hold at `q`, while `BasketEq` stands on the same plan. The
  compatibility is an identity, and is labelled as such below: `own`,
  `Affords`, `valB`, `basket` and `worth` in `CoreGoods` are all built
  from `price N`, so once `q = price N` is proved there is one list
  everywhere, at every node.
- `price_inside_witness`: the headline applied to
  `CoreGoods.goods_witness`. Yearly numbers, unlike tastes, `Mix`, goods
  balance at every node and `BasketEq`, and the determined price there is
  the constant list `fun _ => 1` (`CoreGoods.twoG_price`). The witness is
  non-vacuous in the usual sense: it applies the headline to a concrete
  equilibrium whose households differ, it does not restate it.

## NEGATIVE

- `no_price_without_productive_NEGATIVE`: drop `Productive N.A` (the
  `prod` field of `GoodsReg`, the hypothesis uniqueness rests on) and
  determination fails outright, not only uniqueness. With `A` the
  identity and `b = ![1, 1] > 0`, the cost equation reads `q 0 = q 0 + 1`:
  no list at all, nonnegative or not, covers inputs and value added.
  Positive value added alone does not determine a price.
- `supplied_price_NEGATIVE`: under `GoodsReg`, any list other than
  `price N` either has a negative entry or fails the cost equation at
  some good. A price cannot be supplied from outside and still stand
  inside `GoodsNode` / `BasketEq` / `Mix` at these `A` and `b`.

## Limits, stated plainly

- The determined price is fixed across nodes. It is determined by the
  primitives `A` and `b` under like technology in every sector; the node
  quantities, the plan and the votes do not move it, and nothing here
  makes them. Unlike sector parts, where prices move with capital
  (`CoreSectors.price_moves`; the moving-prices draft's counterexample
  shows no fixed list, even rescaled node by node, matches those prices
  at two capitals), joined to unlike baskets inside one `GoodsNode` /
  `BasketEq` remain OPEN. This file does not close that join; it shows
  exactly which list the present equilibrium determines and uses.
- The worth-one baskets are assumptions, not conclusions of the node
  equilibrium: `cap_one`, `chip_one`, `run_one`, `adm_one` are fields of
  `GoodsReg`, stated at `price N`. `price_inside` rewrites them at the
  determined `q`; it does not derive them from goods balance, and a
  system whose baskets are not worth one at the determined price is
  outside `GoodsReg` before any node is reached.
- `Mix` is likewise assumed, as in `goods_loop`: enough, not shown
  needed here. Dropping `Mix` does not undetermine the price —
  `price_determined` does not use it — it is the goods balance at a last
  date that fails without it (`CoreGoods.last_date_NEGATIVE`).
- Tastes, inputs and value added are primitives. `θ`, `A` and `b` are
  supplied as the goods system; what is determined, and proved unique,
  is the price list they imply. No claim is made that the equilibrium
  chooses tastes, technology or the baskets.
-/

namespace CoreGoodsPriceInside

open Finset
open DatedJointExistence InstitutionalAccessControl EndogenousLoopClosure CompleteLoopProduction
  CompleteLoopRationed CompleteLoopTree CompleteLoopTreeInf CompleteLoopRepairRisk
  CompleteLoopRepairTree CompleteLoopRepairLedger CompleteLoopRepairInfinite CompleteLoopNodeRange
  CompleteLoopVoteTreeHouse CompleteLoopVoteTree CompleteLoopVoteTreeRange CompleteLoopVoteTight
  CompleteLoopVoteTreeChain CompleteLoopVoteTreeCut CompleteLoopVoteTreeJoin
  CompleteLoopVoteMarket CrraGeneralSigma CoreFirms CoreJointTuple
open CoreGoods (Goods GoodsReg Mix GoodsNode BasketEq price worth basket comp twoG twoG_price)
open CompleteLoopTreeRangeWitness CoreSectors CompleteLoopVoteTreeWitness

variable {G I : Type*} [Fintype G] [DecidableEq G] {N : Goods G I}

/-! ## The price is determined by `A` and `b` -/

/-- **The price is determined, not supplied (PROVED).** Under `GoodsReg N`
there is exactly one nonnegative list covering inputs and value added, and
it is `CoreGoods.price N`. Existence is `CoreGoods.price_eq` with
`CoreGoods.price_pos`; uniqueness is `HawkinsSimon.price_unique` at the
productive input matrix. -/
theorem price_determined (r : GoodsReg N) :
    ∃! q : G → ℝ, (∀ g, 0 ≤ q g) ∧
      ∀ h, q h = ∑ g, q g * N.A g h + N.b h := by
  obtain ⟨p, -, huniq⟩ :=
    HawkinsSimon.price_unique r.prod (fun h => (r.b_pos h).le)
  have hprice : price N = p := huniq _
    ⟨fun g => (CoreGoods.price_pos r g).le, funext fun h => by
      rw [CoreGoods.price_eq r h]
      simp [Matrix.vecMul, Matrix.dotProduct]⟩
  refine ⟨price N, ⟨fun g => (CoreGoods.price_pos r g).le,
    fun h => CoreGoods.price_eq r h⟩, fun q hq => ?_⟩
  have hqp : q = p := huniq q
    ⟨hq.1, funext fun h => by
      rw [hq.2 h]
      simp [Matrix.vecMul, Matrix.dotProduct]⟩
  rw [hqp, ← hprice]

/-- **Any nonnegative cost-covering list is the determined price (PROVED).** -/
theorem eq_price_of_cost (r : GoodsReg N) {q : G → ℝ} (hq0 : ∀ g, 0 ≤ q g)
    (hq : ∀ h, q h = ∑ g, q g * N.A g h + N.b h) : q = price N :=
  (price_determined r).unique ⟨hq0, hq⟩
    ⟨fun g => (CoreGoods.price_pos r g).le, fun h => CoreGoods.price_eq r h⟩

/-- **NEGATIVE: a supplied price cannot stand (PROVED).** Under `GoodsReg`,
a list other than `price N` either goes negative somewhere or fails to
cover inputs and value added at some good. -/
theorem supplied_price_NEGATIVE (r : GoodsReg N) {q : G → ℝ} (hq : q ≠ price N) :
    ¬ ((∀ g, 0 ≤ q g) ∧ ∀ h, q h = ∑ g, q g * N.A g h + N.b h) :=
  fun h => hq (eq_price_of_cost r h.1 h.2)

/-! ## The same determined list inside the node equilibrium -/

section Inside

variable {S κ J : Type*} [Fintype S] [Fintype I] [DecidableEq I] [Fintype κ] [Fintype J]
  {V : VTree (IHist S) I κ J} {W : VInf S I κ J} {c s : ℝ}
  {z : Plan (IHist S)} {a : I → IHist S → ℝ}

/-- **The equilibrium price, determined inside (PROVED).** Given `GoodsReg`,
`Mix`, goods balance at every node and `BasketEq` on one plan and one list
of claims, there is a price list `q`, produced here and not supplied, which
is the unique nonnegative list covering inputs and value added, equals
`CoreGoods.price N`, and is simultaneously: the list `Mix` leans tastes
against, the list at which `cap`, `chip`, `run` and `adm` are each worth
one, the list at which every household's basket costs its spending and is
best for its tastes with composite `worth` times spending, the list in the
basket and no-profit clauses of `GoodsNode` at every node, and the list
`BasketEq` is built from. One determined list, everywhere, at every node. -/
theorem price_inside (r : GoodsReg N) (hm : Mix s N)
    (hnode : ∀ n, GoodsNode N V z a n) (hEq : BasketEq N W c z a) :
    ∃ q : G → ℝ,
      (∃! q' : G → ℝ, (∀ g, 0 ≤ q' g) ∧
        ∀ h, q' h = ∑ g, q' g * N.A g h + N.b h) ∧
      q = price N ∧
      (∀ j g, s * (q g * N.cap g) ≤ N.θ j g) ∧
      (∑ g, q g * N.cap g = 1) ∧ (∑ g, q g * N.chip g = 1) ∧
      (∑ g, q g * N.run g = 1) ∧ (∑ g, q g * N.adm g = 1) ∧
      (∀ j, worth N j = ∏ g, (N.θ j g / q g) ^ N.θ j g) ∧
      (∀ j e, 0 ≤ e → (∀ g, basket N j e g = N.θ j g * e / q g) ∧
        ∑ g, q g * basket N j e g = e ∧
        comp (N.θ j) (basket N j e) = worth N j * e ∧
        ∀ x : G → ℝ, (∀ g, 0 ≤ x g) → ∑ g, q g * x g ≤ e →
          comp (N.θ j) x ≤ worth N j * e) ∧
      (∀ n, GoodsNode N V z a n) ∧
      (∀ n j, ∑ g, q g * basket N j (eats V z a j n) g = eats V z a j n ∧
        ∀ x : G → ℝ, (∀ g, 0 ≤ x g) → ∑ g, q g * x g ≤ eats V z a j n →
          comp (N.θ j) x ≤ comp (N.θ j) (basket N j (eats V z a j n))) ∧
      (∀ n h x k l cc, 0 ≤ k → 0 ≤ l → 0 ≤ cc →
        N.b h * x ≤ make V.P.A V.P.α (1 - V.P.α - V.P.γ) V.P.γ k l cc →
        q h * x ≤ ∑ g, q g * (N.A g h * x)
          + (V.P.α * yN V plain z n / kN V plain z n * k
            + (1 - V.P.α - V.P.γ) * yN V plain z n / V.P.Lbar * l
            + priceC V z n * cc)) ∧
      BasketEq N W c z a := by
  refine ⟨price N, price_determined r, rfl, hm, r.cap_one, r.chip_one,
    r.run_one, r.adm_one, fun j => rfl, fun j e he => ?_, hnode,
    fun n j => (hnode n).basket j, fun n => (hnode n).no_profit, hEq⟩
  obtain ⟨-, hcost, hcomp⟩ := CoreGoods.basket_ok r j he
  exact ⟨fun g => rfl, hcost, hcomp,
    fun x hx hc => CoreGoods.basket_best r j hx hc⟩

end Inside

/-! ## Witness: the headline at the yearly numbers -/

/-- **Witness (PROVED).** `CoreGoods.goods_witness` — yearly numbers, two
households with unlike tastes, `Mix`, goods balance at every node,
`BasketEq` — with the headline applied: the price inside that equilibrium
is determined by its `A` and `b`, is the unique nonnegative cost-covering
list, and is the constant list `fun _ => 1`. Nobody supplied it; the two
goods that use each other and the value added `![1 / 2, 7 / 10]` imply it. -/
theorem price_inside_witness :
    ∃ (s cT : ℝ) (z : Plan (IHist Bool)) (a : Fin 2 → IHist Bool → ℝ),
      0 ≤ s ∧ s < 1 ∧ GoodsReg (twoG s ![1, 1 / 2]) ∧ Mix s (twoG s ![1, 1 / 2]) ∧
      (twoG s ![1, 1 / 2]).θ 0 ≠ (twoG s ![1, 1 / 2]).θ 1 ∧
      (∀ n, GoodsNode (twoG s ![1, 1 / 2])
        (voteOn (itree Bool) ihl shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)
          fun _ => cT) z a n) ∧
      BasketEq (twoG s ![1, 1 / 2])
        (onTree shock canonicalInstitutionalState
          (tightRule canonicalInstitutionalState) cutP ownD (1 / 10000)) cT z a ∧
      ∃ q : Fin 2 → ℝ,
        (∃! q' : Fin 2 → ℝ, (∀ g, 0 ≤ q' g) ∧
          ∀ h, q' h = ∑ g, q' g * (twoG s ![1, 1 / 2]).A g h
            + (twoG s ![1, 1 / 2]).b h) ∧
        q = price (twoG s ![1, 1 / 2]) ∧ q = fun _ => 1 ∧
        (∀ j g, s * (q g * (twoG s ![1, 1 / 2]).cap g)
          ≤ (twoG s ![1, 1 / 2]).θ j g) ∧
        (∑ g, q g * (twoG s ![1, 1 / 2]).cap g = 1) ∧
        (∑ g, q g * (twoG s ![1, 1 / 2]).chip g = 1) ∧
        (∑ g, q g * (twoG s ![1, 1 / 2]).run g = 1) ∧
        (∑ g, q g * (twoG s ![1, 1 / 2]).adm g = 1) := by
  obtain ⟨s, cT, z, a, s0, s1, -, r, hm, hne, hnode, hEq, -, -⟩ :=
    CoreGoods.goods_witness
  obtain ⟨q, hdet, hq, hmix, hcap, hchip, hrun, hadm, -, -, -, -, -, -⟩ :=
    price_inside r hm hnode hEq
  exact ⟨s, cT, z, a, s0, s1, r, hm, hne, hnode, hEq, q, hdet, hq,
    by rw [hq, twoG_price], hmix, hcap, hchip, hrun, hadm⟩

/-! ## NEGATIVE: drop productivity and no price stands at all -/

/-- **NEGATIVE: without `Productive`, determination fails (PROVED).** Drop
the `prod` field of `GoodsReg`, keeping value added strictly positive.
With each good using one unit of itself and `b = ![1, 1]`, the cost
equation at good `0` is `q 0 = q 0 + 1`, so there is no price list at all —
existence fails before uniqueness can. Productivity of `A` is the
hypothesis that determines the price inside the equilibrium. -/
theorem no_price_without_productive_NEGATIVE :
    ∃ N : Goods (Fin 2) (Fin 2), (∀ h, 0 < N.b h) ∧
      ¬ ∃ q : Fin 2 → ℝ, (∀ g, 0 ≤ q g) ∧
        ∀ h, q h = ∑ g, q g * N.A g h + N.b h := by
  refine ⟨{ A := !![1, 0; 0, 1], b := ![1, 1], θ := fun _ => ![1 / 2, 1 / 2],
      cap := ![1, 0], chip := ![0, 1], run := ![0, 1], adm := ![1 / 2, 1 / 2] },
    fun h => by fin_cases h <;> norm_num, ?_⟩
  rintro ⟨q, -, hcost⟩
  have h0 := hcost 0
  have h0' : q 0 = q 0 + 1 := by simpa [Fin.sum_univ_two] using h0
  linarith

end CoreGoodsPriceInside

#print axioms CoreGoodsPriceInside.price_determined
#print axioms CoreGoodsPriceInside.eq_price_of_cost
#print axioms CoreGoodsPriceInside.supplied_price_NEGATIVE
#print axioms CoreGoodsPriceInside.price_inside
#print axioms CoreGoodsPriceInside.price_inside_witness
#print axioms CoreGoodsPriceInside.no_price_without_productive_NEGATIVE
