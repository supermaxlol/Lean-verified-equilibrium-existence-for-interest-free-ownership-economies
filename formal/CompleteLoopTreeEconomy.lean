/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCapitalRange
import CompleteLoopTree

/-!
# Production on the event tree: one definition

**Status: PROVED.**

This file fixes the one production economy on an event tree that the
institution's file and the existence proof both use. It has the technology
of the single chain (`CompleteLoopOneChain.Econ`) and the households of
`CompleteLoopTree`.

- At a node with capital `K` the gross return on claims is `retN E rn K`:
  capital income and the rent `rn K`, per unit of capital. The core case is
  `rent E.P`, the profit compute makes over its running cost when capacity
  is short (`CompleteLoopJoins.rent`). It belongs to the owners, as in the
  votes piece. With `rn = 0` nobody receives it, as in the single chain.
- Household `j` earns its labour share of gross wages `(1 - α - γ) Y(K)` and
  owes its labour share of the levy. The levy `tx n K` is in goods, and may
  depend on the node and on the capital there. A levy that is a share of
  output and a levy that is a fixed amount of goods are both of this form.
- The switch `kap`, the node chances `p` and the utilities `ut` are
  arguments. The weights are patience to the date times the node's chance.
- Claims at a closed node wear out at the technology's own rate `δ`.

The fields `σ`, `lam` and `shi` of `Econ` are not used here. The levy comes
from `tx` and curvature from `ut`.

- `TreeEq`: an equilibrium in claims. Every plan is feasible (no borrowing,
  and the limit at closed nodes) and best among the feasible ones, and
  capital carried out of a node is the sum of the claims carried out.
- `treeEq_of_hyp` (**PROVED**): `CompleteLoopTree.tree_equilibrium` gives one
  whenever `THyp` holds.
- `Plans`: feasible plans that clear the market, on a tree of any size.
- `ain_total`, `goods_node` (**PROVED**): in any equilibrium the claims
  brought into a node add up to its capital, and goods balance there with
  the levy and compute's share net of the rent. `goods_core`: with the core's
  rent, what compute uses up is its running cost alone, so no goods are lost
  when compute is scarce.
- `closed_capital` (**PROVED**): at a closed node the capital carried out is
  at most the undepreciated part of the capital there.

`THyp` asks for bounded returns near zero capital, so it does not hold for
this economy as it stands. Existence with production is proved elsewhere.

## Two things this file does not close

- **Where the levy goes.** `goods_node` books the whole levy as used up at the
  node. That is right only for the part the levy's receiver uses. For the
  institution, `CompleteLoopRepairLedger` splits it into administration, the
  stock carried on and what a cut destroys, and gives the one levy rule under
  which nothing piles up.
- **Compute capacity is free.** It is the same at every node, costs nothing and
  never wears out. Votes on investment, paid from the rent, are to close this.
-/

namespace CompleteLoopTreeEconomy

open Finset
open DatedJointExistence EndogenousLoopClosure CompleteLoopRationed CompleteLoopJoins
  CompleteLoopProduction CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree

variable {Nd I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- **The gross return on claims**: capital income and rent per unit of
capital. -/
noncomputable def retN (E : Econ I κ J) (rn : ℝ → ℝ) (K : ℝ) : ℝ := (capI E K + rn K) / K

/-- Without rent the return is the single chain's. -/
theorem retN_zero (E : Econ I κ J) : retN E (fun _ => 0) = Rk E := by
  funext K; unfold retN Rk CompleteLoopCRRAGeneric.retG; rw [add_zero]

/-- **The production economy on a tree.** -/
noncomputable def prodTree (E : Econ I κ J) (rn : ℝ → ℝ) (tr : CompleteLoopTree.Tree Nd)
    (tx : Nd → ℝ → ℝ) (kap p : Nd → ℝ) (ut : I → ℝ → ℝ) : TreeEcon Nd I where
  tr := tr
  K0 := E.P.K0
  R := fun _ K => retN E rn K
  y := fun j n K => E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K)
  F0 := fun j => E.P.x0 j * E.P.K0
  π := fun j n => E.P.β j ^ tr.rank n * p n
  u := ut
  κ := kap
  dep := E.P.δ

/-- **An equilibrium on a tree, in claims.** -/
structure TreeEq [Fintype Nd] (T : TreeEcon Nd I) (S : Nd → ℝ) (a : I → Nd → ℝ) : Prop where
  feas : ∀ j, Feasible T S j (a j)
  best : ∀ j b, Feasible T S j b → valA T S j b ≤ valA T S j (a j)
  clear : ∀ n, S n = ∑ j, a j n

/-- **Plans that are feasible and clear the market.** Nothing here is about
the best plan, or about the size of the tree. The accounts below need only
this, so they hold on infinite trees too. -/
structure Plans (T : TreeEcon Nd I) (S : Nd → ℝ) (a : I → Nd → ℝ) : Prop where
  feas : ∀ j, Feasible T S j (a j)
  clear : ∀ n, S n = ∑ j, a j n

theorem TreeEq.plans [Fintype Nd] {T : TreeEcon Nd I} {S : Nd → ℝ} {a : I → Nd → ℝ}
    (h : TreeEq T S a) : Plans T S a := ⟨h.feas, h.clear⟩

/-- `tree_equilibrium` gives a `TreeEq`. -/
theorem treeEq_of_hyp [Fintype Nd] {T : TreeEcon Nd I} {M d Λ ybar Rb Yb : ℝ}
    (H : THyp T M d Λ ybar Rb Yb) : ∃ S a, TreeEq T S a := by
  obtain ⟨S, hS, s, hs, hclear, -⟩ := tree_equilibrium H
  exact ⟨S, fun j => acl T S j (s j), fun j => feasible_acl H hS j (hs j).1,
    fun j b hb => (hs j).2.1 b hb, hclear⟩

section Plan

variable {E : Econ I κ J} {rn : ℝ → ℝ} {tr : CompleteLoopTree.Tree Nd}
  {tx : Nd → ℝ → ℝ} {kap p : Nd → ℝ}
  {ut : I → ℝ → ℝ} {S : Nd → ℝ} {a : I → Nd → ℝ}

/-- **Claims brought into a node add up to its capital (PROVED).** -/
theorem plan_ain_total (hx : ∑ j, E.P.x0 j = 1) (h : Plans (prodTree E rn tr tx kap p ut) S a)
    (n : Nd) :
    ∑ j, ain (prodTree E rn tr tx kap p ut) j (a j) n = Kof (prodTree E rn tr tx kap p ut) S n := by
  show ∑ j, (match tr.par n with
      | none => E.P.x0 j * E.P.K0
      | some m => a j m) = match tr.par n with
      | none => E.P.K0
      | some m => S m
  rcases tr.par n with _ | m
  · show ∑ j, E.P.x0 j * E.P.K0 = E.P.K0
    rw [← sum_mul, hx, one_mul]
  · exact (h.clear m).symm

/-- **Goods balance at every node (PROVED).** Consumption, capital carried
out, the levy and compute's share net of the rent use up output and the
undepreciated capital. -/
theorem plan_goods_node (hx : ∑ j, E.P.x0 j = 1) (hℓ : ∑ j, E.ℓ j = 1)
    (h : Plans (prodTree E rn tr tx kap p ut) S a) (n : Nd)
    (hK : 0 < Kof (prodTree E rn tr tx kap p ut) S n) :
    ∑ j, cnsA (prodTree E rn tr tx kap p ut) S j (a j) n + S n
        + tx n (Kof (prodTree E rn tr tx kap p ut) S n)
        + (E.P.γ * E.Y (Kof (prodTree E rn tr tx kap p ut) S n)
          - rn (Kof (prodTree E rn tr tx kap p ut) S n))
      = E.Y (Kof (prodTree E rn tr tx kap p ut) S n)
        + (1 - E.P.δ) * Kof (prodTree E rn tr tx kap p ut) S n := by
  have hin := plan_ain_total hx h n
  set K := Kof (prodTree E rn tr tx kap p ut) S n with hKd
  have hret : retN E rn K * K = E.P.α * E.Y K + (1 - E.P.δ) * K + rn K := by
    unfold retN capI
    field_simp
  have hV : ∑ j, VA (prodTree E rn tr tx kap p ut) S j (a j) n
      = retN E rn K * K + ((1 - E.P.α - E.P.γ) * E.Y K - tx n K) := by
    show ∑ j, (retN E rn K * ain (prodTree E rn tr tx kap p ut) j (a j) n
      + E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K)) = _
    rw [sum_add_distrib, ← mul_sum, hin, ← sum_mul, hℓ, one_mul]
  unfold cnsA
  rw [sum_sub_distrib, hV, h.clear n, hret]
  ring

/-- What compute uses up is its share of output less its rent: the unit cost
of the quantity the market clears at. -/
theorem running_cost [DecidableEq J] {P : CanonicalPrimitives I κ J} (hP : Regular P)
    (hαγ : P.α + P.γ < 1) {K : ℝ} (hK : 0 < K) :
    P.γ * outR P K - rent P K = uc P * (clearPC P K).2 := by
  rw [← compute_share hP hαγ hK]
  unfold rent uc
  ring

/-- **Goods balance with the core's rent (PROVED).** Output and the
undepreciated capital go to consumption, capital carried out, the levy and
the running cost of the compute in use. Nothing else leaves the economy,
whether compute is scarce or not. -/
theorem plan_goods_core [DecidableEq J] (hP : Regular E.P) (hαγ : E.P.α + E.P.γ < 1)
    (hY : E.Y = outR E.P) (hℓ : ∑ j, E.ℓ j = 1)
    (h : Plans (prodTree E (rent E.P) tr tx kap p ut) S a) (n : Nd)
    (hK : 0 < Kof (prodTree E (rent E.P) tr tx kap p ut) S n) :
    ∑ j, cnsA (prodTree E (rent E.P) tr tx kap p ut) S j (a j) n + S n
        + tx n (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)
        + uc E.P * (clearPC E.P (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)).2
      = outR E.P (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)
        + (1 - E.P.δ) * Kof (prodTree E (rent E.P) tr tx kap p ut) S n := by
  have hg := plan_goods_node hP.x0_sum hℓ h n hK
  rw [hY, running_cost hP hαγ hK] at hg
  exact hg

/-- **At a closed node capital wears out (PROVED).** -/
theorem plan_closed_capital (hx : ∑ j, E.P.x0 j = 1)
    (h : Plans (prodTree E rn tr tx kap p ut) S a) {n : Nd} (h0 : kap n = 0) :
    S n ≤ (1 - E.P.δ) * Kof (prodTree E rn tr tx kap p ut) S n := by
  rw [h.clear n, ← plan_ain_total hx h n, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 := ((h.feas j n).2).trans (min_le_left _ _)
  have h2 : (prodTree E rn tr tx kap p ut).κ n = 0 := h0
  rw [h2, zero_mul, zero_add, sub_zero, one_mul] at h1
  exact h1

end Plan

/-! ### The same in an equilibrium -/

section Accounts

variable {E : Econ I κ J} {rn : ℝ → ℝ} {tr : CompleteLoopTree.Tree Nd}
  {tx : Nd → ℝ → ℝ} {kap p : Nd → ℝ}
  {ut : I → ℝ → ℝ} [Fintype Nd] {S : Nd → ℝ} {a : I → Nd → ℝ}

/-- **Claims brought into a node add up to its capital (PROVED).** -/
theorem ain_total (hx : ∑ j, E.P.x0 j = 1) (h : TreeEq (prodTree E rn tr tx kap p ut) S a)
    (n : Nd) :
    ∑ j, ain (prodTree E rn tr tx kap p ut) j (a j) n = Kof (prodTree E rn tr tx kap p ut) S n :=
  plan_ain_total hx h.plans n

/-- **Goods balance at every node (PROVED).** Consumption, capital carried
out, the levy and compute's share net of the rent use up output and the
undepreciated capital. -/
theorem goods_node (hx : ∑ j, E.P.x0 j = 1) (hℓ : ∑ j, E.ℓ j = 1)
    (h : TreeEq (prodTree E rn tr tx kap p ut) S a) (n : Nd)
    (hK : 0 < Kof (prodTree E rn tr tx kap p ut) S n) :
    ∑ j, cnsA (prodTree E rn tr tx kap p ut) S j (a j) n + S n
        + tx n (Kof (prodTree E rn tr tx kap p ut) S n)
        + (E.P.γ * E.Y (Kof (prodTree E rn tr tx kap p ut) S n)
          - rn (Kof (prodTree E rn tr tx kap p ut) S n))
      = E.Y (Kof (prodTree E rn tr tx kap p ut) S n)
        + (1 - E.P.δ) * Kof (prodTree E rn tr tx kap p ut) S n :=
  plan_goods_node hx hℓ h.plans n hK

/-- **Goods balance with the core's rent (PROVED).** Output and the
undepreciated capital go to consumption, capital carried out, the levy and
the running cost of the compute in use. Nothing else leaves the economy,
whether compute is scarce or not. -/
theorem goods_core [DecidableEq J] (hP : Regular E.P) (hαγ : E.P.α + E.P.γ < 1)
    (hY : E.Y = outR E.P) (hℓ : ∑ j, E.ℓ j = 1)
    (h : TreeEq (prodTree E (rent E.P) tr tx kap p ut) S a) (n : Nd)
    (hK : 0 < Kof (prodTree E (rent E.P) tr tx kap p ut) S n) :
    ∑ j, cnsA (prodTree E (rent E.P) tr tx kap p ut) S j (a j) n + S n
        + tx n (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)
        + uc E.P * (clearPC E.P (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)).2
      = outR E.P (Kof (prodTree E (rent E.P) tr tx kap p ut) S n)
        + (1 - E.P.δ) * Kof (prodTree E (rent E.P) tr tx kap p ut) S n :=
  plan_goods_core hP hαγ hY hℓ h.plans n hK

/-- **At a closed node capital wears out (PROVED).** -/
theorem closed_capital (hx : ∑ j, E.P.x0 j = 1)
    (h : TreeEq (prodTree E rn tr tx kap p ut) S a) {n : Nd} (h0 : kap n = 0) :
    S n ≤ (1 - E.P.δ) * Kof (prodTree E rn tr tx kap p ut) S n :=
  plan_closed_capital hx h.plans h0

end Accounts

end CompleteLoopTreeEconomy

#print axioms CompleteLoopTreeEconomy.retN_zero
#print axioms CompleteLoopTreeEconomy.TreeEq.plans
#print axioms CompleteLoopTreeEconomy.treeEq_of_hyp
#print axioms CompleteLoopTreeEconomy.plan_ain_total
#print axioms CompleteLoopTreeEconomy.plan_goods_node
#print axioms CompleteLoopTreeEconomy.running_cost
#print axioms CompleteLoopTreeEconomy.plan_goods_core
#print axioms CompleteLoopTreeEconomy.plan_closed_capital
#print axioms CompleteLoopTreeEconomy.ain_total
#print axioms CompleteLoopTreeEconomy.goods_node
#print axioms CompleteLoopTreeEconomy.goods_core
#print axioms CompleteLoopTreeEconomy.closed_capital
