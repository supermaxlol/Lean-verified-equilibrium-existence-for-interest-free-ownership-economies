/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import CoreHits

/-!
# Losses borne by named owners who differ, and a stock that is lost

Reconciliation against main `49bf9c62`. Already on main: `CoreHits`
damages stocks unlike and mends them the same date, paid by named
people (`hit_node`, `owners_bear`); `CoreHits.alone_NEGATIVE` shows
holders of a damaged stock alone would not get one return;
`CorePartPrices` prices parts when people are alike in proportion.
Named OPEN there: a stock that is lost and not rebuilt, and people
who differ in which stocks they hold.

This module is only that remainder, as accounting. Holdings of each
stock by each named owner are supplied; a loss on a stock is borne
by that stock's owners in proportion to their holding of it, and
the stock left is the stock less the loss, with no mending added
back. Exact reuse, applied in a proof: `CoreHits.owners_bear`
(the core's shared levy at split one, beside the by-stock bearing).

**Status: PARTIAL.** Holdings and losses are supplied. No price,
trade, best plan, vote or equilibrium with differing owners is
claimed; those remain OPEN. What is proved is who bears a loss,
that the borne losses add to the loss, that the stock left is
exactly the stock less the loss, and that equal total claims do
not imply equal losses borne.
-/

namespace LossesNamedOwners

open Finset

variable {I G : Type*} [Fintype I] [Fintype G]

/-- The stock of `g`: what its named owners hold of it, together. -/
def stockOf (h : I → G → ℝ) (g : G) : ℝ := ∑ i, h i g

/-- What owner `i` bears of the losses `ℓ`: on each stock, the loss
times the owner's part of that stock. Owners who hold unlike parts
of a damaged stock bear unlike amounts. -/
def borne (h : I → G → ℝ) (ℓ : G → ℝ) (i : I) : ℝ :=
  ∑ g, ℓ g * (h i g / stockOf h g)

/-- What owner `i` is left holding of stock `g` after its loss, with
nothing mended or rebuilt: the holding less the owner's part of
the loss. -/
def left (h : I → G → ℝ) (ℓ : G → ℝ) (i : I) (g : G) : ℝ :=
  h i g - ℓ g * (h i g / stockOf h g)

/-- The losses borne by the named owners add up to the losses
themselves: no part of a loss is left unnamed, and none is counted
twice. -/
theorem sum_borne (h : I → G → ℝ) (ℓ : G → ℝ)
    (hstock : ∀ g, stockOf h g ≠ 0) :
    ∑ i, borne h ℓ i = ∑ g, ℓ g := by
  unfold borne
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.mul_sum]
  have hsum : ∑ i, h i g / stockOf h g = 1 := by
    rw [← Finset.sum_div]
    exact div_self (hstock g)
  rw [hsum, mul_one]

/-- A stock that is lost is not rebuilt: what its owners are left
holding adds up to the stock less its loss, exactly. -/
theorem sum_left (h : I → G → ℝ) (ℓ : G → ℝ) (g : G)
    (hstock : stockOf h g ≠ 0) :
    ∑ i, left h ℓ i g = stockOf h g - ℓ g := by
  unfold left
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    div_self hstock, mul_one]
  rfl

/-- With a positive loss the stock left is strictly less than the
stock there was: the loss is not made good inside this accounting. -/
theorem stock_lost (h : I → G → ℝ) (ℓ : G → ℝ) (g : G)
    (hstock : stockOf h g ≠ 0) (hloss : 0 < ℓ g) :
    ∑ i, left h ℓ i g < stockOf h g := by
  rw [sum_left h ℓ g hstock]
  linarith

/-- No owner is left holding a negative amount of a stock whose
loss does not exceed the stock. -/
theorem left_nonneg (h : I → G → ℝ) (ℓ : G → ℝ) (i : I) (g : G)
    (hhold : 0 ≤ h i g) (hstock : 0 < stockOf h g)
    (hloss : ℓ g ≤ stockOf h g) :
    0 ≤ left h ℓ i g := by
  unfold left
  have hpart : ℓ g * (h i g / stockOf h g) ≤ h i g := by
    rw [mul_div_assoc]
    rw [div_le_iff₀ hstock]
    nlinarith [hloss, hhold, hstock.le]
  linarith

/-- When only one stock is damaged, owners with unlike parts of
that stock bear unlike losses. -/
theorem borne_differ (h : I → G → ℝ) (ℓ : G → ℝ) {g₀ : G}
    (honly : ∀ g, g ≠ g₀ → ℓ g = 0) (hloss : 0 < ℓ g₀)
    {i j : I}
    (hshare : h i g₀ / stockOf h g₀ ≠ h j g₀ / stockOf h g₀) :
    borne h ℓ i ≠ borne h ℓ j := by
  have hone : ∀ k : I, borne h ℓ k
      = ℓ g₀ * (h k g₀ / stockOf h g₀) := by
    intro k
    unfold borne
    apply Finset.sum_eq_single g₀
    · intro g _ hg
      rw [honly g hg, zero_mul]
    · intro hg
      exact absurd (Finset.mem_univ g₀) hg
  rw [hone i, hone j]
  exact fun he => hshare (mul_left_cancel₀ hloss.ne' he)

/-- Beside the by-stock bearing, the core's own rule at split one:
each household pays for the mending by its share of all claims
(`CoreHits.owners_bear`, applied). The two rules name different
payers in general, as the witness below shows. -/
theorem core_pays_by_claims {Nd κ J : Type*} [Fintype κ] [Fintype J]
    [DecidableEq I] [DecidableEq G]
    (N : CoreSectors.Net G)
    (V : CompleteLoopVoteTree.VTree Nd I κ J)
    (z : CompleteLoopVoteTree.Plan Nd) (a : I → Nd → ℝ)
    (x : G → ℝ) (L : ℝ) {n : Nd} (h1 : z n 2 = 1) (j : I) :
    CoreHits.pays V z a x n j
      = CompleteLoopVoteTree.xN V CompleteLoopVoteTree.plain z a n j
        * ∑ g, CoreHits.loss V z x n g :=
  CoreHits.owners_bear (N := N) (L := L) h1 j

/-- Witness: two owners with equal total claims, held unlike. The
first holds 90 of the first stock and 10 of the second, the second
owner the reverse. A loss of 50 on the first stock alone is borne
45 by the first owner and 5 by the second, the borne losses add to
50, and the first stock left is 50 of the 100 there was. -/
theorem witness_differ :
    borne ![![90, 10], ![10, 90]] ![50, 0] 0 = 45 ∧
    borne ![![90, 10], ![10, 90]] ![50, 0] 1 = 5 ∧
    ∑ i, borne ![![90, 10], ![10, 90]] ![50, 0] i = 50 ∧
    ∑ i, left ![![90, 10], ![10, 90]] ![50, 0] i 0 = 50 ∧
    (∑ g, ![![90, 10], ![10, 90]] 0 g)
      = ∑ g, ![![90, 10], ![10, 90]] 1 g := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [borne, left, stockOf, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

/-- NEGATIVE, dropping the bound that a loss does not exceed its
stock: a loss of 150 on a stock of 100 leaves its owners holding
-50 together, and the owner who held 90 of it is left at -45. A
loss larger than the stock cannot be borne by its owners alone
without somebody owing what is not there. -/
theorem loss_above_stock_NEGATIVE :
    ∑ i, left ![![90, 10], ![10, 90]] ![150, 0] i 0 = -50 ∧
    left ![![90, 10], ![10, 90]] ![150, 0] 0 0 = -45 := by
  constructor <;>
    simp [left, stockOf, Finset.sum_fin_eq_sum_range,
      Finset.sum_range_succ] <;> norm_num

end LossesNamedOwners

#print axioms LossesNamedOwners.sum_borne
#print axioms LossesNamedOwners.sum_left
#print axioms LossesNamedOwners.borne_differ
#print axioms LossesNamedOwners.core_pays_by_claims
#print axioms LossesNamedOwners.witness_differ
#print axioms LossesNamedOwners.loss_above_stock_NEGATIVE
