/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CompleteLoopCapitalRange
import CompleteLoopTree

/-!
# Production on the event tree: one definition

This file fixes the one production economy on an event tree that the
institution's file and the existence proof both use. It has the technology
of the single chain (`CompleteLoopOneChain.Econ`) and the households of
`CompleteLoopTree`.

- At a node with capital `K` the gross return on claims is `Rk E K`, capital
  income per unit of capital.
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
- `ain_total`, `goods_node` (**PROVED**): in any equilibrium the claims
  brought into a node add up to its capital, and goods balance there with
  the levy and compute's share.
- `closed_capital` (**PROVED**): at a closed node the capital carried out is
  at most the undepreciated part of the capital there.

`THyp` asks for bounded returns near zero capital, so it does not hold for
this economy as it stands. Existence with production is proved elsewhere.
-/

namespace CompleteLoopTreeEconomy

open Finset
open DatedJointExistence CompleteLoopProduction CompleteLoopOneChain CompleteLoopCapitalRange
  CompleteLoopTree

variable {Nd I κ J : Type*} [Fintype I] [Fintype κ] [Fintype J]

/-- **The production economy on a tree.** -/
noncomputable def prodTree (E : Econ I κ J) (tr : CompleteLoopTree.Tree Nd) (tx : Nd → ℝ → ℝ)
    (kap p : Nd → ℝ) (ut : I → ℝ → ℝ) : TreeEcon Nd I where
  tr := tr
  K0 := E.P.K0
  R := fun _ K => Rk E K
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

/-- `tree_equilibrium` gives a `TreeEq`. -/
theorem treeEq_of_hyp [Fintype Nd] {T : TreeEcon Nd I} {M d Λ ybar Rb Yb : ℝ}
    (H : THyp T M d Λ ybar Rb Yb) : ∃ S a, TreeEq T S a := by
  obtain ⟨S, hS, s, hs, hclear, -⟩ := tree_equilibrium H
  exact ⟨S, fun j => acl T S j (s j), fun j => feasible_acl H hS j (hs j).1,
    fun j b hb => (hs j).2.1 b hb, hclear⟩

section Accounts

variable {E : Econ I κ J} {tr : CompleteLoopTree.Tree Nd} {tx : Nd → ℝ → ℝ} {kap p : Nd → ℝ}
  {ut : I → ℝ → ℝ} [Fintype Nd] {S : Nd → ℝ} {a : I → Nd → ℝ}

/-- **Claims brought into a node add up to its capital (PROVED).** -/
theorem ain_total (hx : ∑ j, E.P.x0 j = 1) (h : TreeEq (prodTree E tr tx kap p ut) S a) (n : Nd) :
    ∑ j, ain (prodTree E tr tx kap p ut) j (a j) n = Kof (prodTree E tr tx kap p ut) S n := by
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
out, the levy and compute's share use up output and the undepreciated
capital. -/
theorem goods_node (hx : ∑ j, E.P.x0 j = 1) (hℓ : ∑ j, E.ℓ j = 1)
    (h : TreeEq (prodTree E tr tx kap p ut) S a) (n : Nd)
    (hK : 0 < Kof (prodTree E tr tx kap p ut) S n) :
    ∑ j, cnsA (prodTree E tr tx kap p ut) S j (a j) n + S n
        + tx n (Kof (prodTree E tr tx kap p ut) S n)
        + E.P.γ * E.Y (Kof (prodTree E tr tx kap p ut) S n)
      = E.Y (Kof (prodTree E tr tx kap p ut) S n)
        + (1 - E.P.δ) * Kof (prodTree E tr tx kap p ut) S n := by
  have hin := ain_total hx h n
  set K := Kof (prodTree E tr tx kap p ut) S n with hKd
  have hret : Rk E K * K = E.P.α * E.Y K + (1 - E.P.δ) * K := by
    unfold Rk CompleteLoopCRRAGeneric.retG capI
    field_simp
  have hV : ∑ j, VA (prodTree E tr tx kap p ut) S j (a j) n
      = Rk E K * K + ((1 - E.P.α - E.P.γ) * E.Y K - tx n K) := by
    show ∑ j, (Rk E K * ain (prodTree E tr tx kap p ut) j (a j) n
      + E.ℓ j * ((1 - E.P.α - E.P.γ) * E.Y K - tx n K)) = _
    rw [sum_add_distrib, ← mul_sum, hin, ← sum_mul, hℓ, one_mul]
  unfold cnsA
  rw [sum_sub_distrib, hV, h.clear n, hret]
  ring

/-- **At a closed node capital wears out (PROVED).** -/
theorem closed_capital (hx : ∑ j, E.P.x0 j = 1)
    (h : TreeEq (prodTree E tr tx kap p ut) S a) {n : Nd} (h0 : kap n = 0) :
    S n ≤ (1 - E.P.δ) * Kof (prodTree E tr tx kap p ut) S n := by
  rw [h.clear n, ← ain_total hx h n, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have h1 := ((h.feas j n).2).trans (min_le_left _ _)
  have h2 : (prodTree E tr tx kap p ut).κ n = 0 := h0
  rw [h2, zero_mul, zero_add, sub_zero, one_mul] at h1
  exact h1

end Accounts

end CompleteLoopTreeEconomy
