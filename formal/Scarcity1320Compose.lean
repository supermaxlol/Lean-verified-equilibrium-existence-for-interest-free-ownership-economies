/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import EndogenousFactorPriceClearing

/-!
# Scarcity 1320 compose (Stage 1687)

Roadmap closure 1667--1696, Milestone 48, Stage 1687:
`Scarcity1320Compose`. Integrated in v2.34. Classified COMPOSE by the overlap audit. The Stage 1656
capstone price leg is the unit-cost pin; Stage 1320
`EndogenousFactorPriceClearing` already proves the general price:
existence of a clearing tuple at slack or scarcity price,
uniqueness, the price floor and the clearing identities. Draft
Stage 1643 composed these at a supplied tuple. This stage composes
existence itself, so no clearing tuple is supplied.

**Results.** `scarcity_clearing_exists`: from primitives alone a
clearing tuple exists, its price is at or above unit cost, it is
in the slack or binding regime, and its price/quantity/spending
are the unique clearing values. Identities (Euler exhaustion,
spending pin, split, marginal product, positive factor prices)
hold at the constructed tuple under `α + γ < 1`.

**Built on.** Stage 1320 `endogenous_clearing_exists`,
`clearing_price_floor`, `clearing_regimes`, `clearing_identities`,
`clearing_price_unique`, `no_clearing_below_cost_or_capacity`,
`witness_clearing`, all composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives `A α γ K L q a cap`, positivity, `α + γ < 1`, unit cost positive, capacities non-negative with positive total | Supplied |
| Clearing tuple `w r p C cons invG Mh x` | Derived: constructed by Stage 1320 existence |
| Price floor, regime, identities, uniqueness | Derived at the constructed tuple |
| Identification of this tuple with a Stage 1321 date selection | Not claimed; Stage 1695 joins, does not identify |
| Price formation dynamics | Not claimed; Stage 1690 is the scalar market |

**NEGATIVE.** `no_clearing_below_cost_NEGATIVE`: no clearing tuple
exists below unit cost or with non-positive total capacity (Stage
1320). Scarcity raises price; it does not create capacity.

**Non-vacuity.** `witness_concrete`: Stage 1320 `witness_clearing`,
binding regime at price `2` above unit cost `1`.

**Status: PROVED (COMPOSE).** The general clearing price exists
and is unique from primitives; the unit-cost pin is its slack
special case. What remains for the joint tuple is identification
with the Stage 1321 selection, named in Stage 1695.

**Not claimed.** That the Stage 1656 tuple's price is this price
at binding dates; that identification is not supplied here.
-/

namespace Scarcity1320Compose

open EndogenousFactorPriceClearing

variable {κ J : Type*} [Fintype κ] [Fintype J] [DecidableEq J]

/-- **Headline (COMPOSE).** Clearing exists from primitives, with
floor, regime, identities and uniqueness at the constructed
tuple. -/
theorem scarcity_clearing_exists (A α γ K L : ℝ) (q a : κ → ℝ)
    (cap : J → ℝ)
    (hα : 0 < α) (hαγ : α + γ < 1) (hA : 0 < A) (hK : 0 < K)
    (hL : 0 < L) (hγ : 0 < γ) (hγ1 : γ < 1)
    (huc : 0 < JointComputeFactorChoice.unitCost q a)
    (hcap : ∀ j : J, 0 ≤ cap j)
    (hcapPos : 0 < ∑ j, cap j) :
    ∃ w r p C cons invG Mh : ℝ, ∃ x : J → ℝ,
      FactorPriceClearing A α γ K L q a cap w r p C cons invG Mh x ∧
      JointComputeFactorChoice.unitCost q a ≤ p ∧
      ((p = JointComputeFactorChoice.unitCost q a ∧
          (p - JointComputeFactorChoice.unitCost q a) * C = 0 ∧
          C ≤ ∑ j, cap j) ∨
        (JointComputeFactorChoice.unitCost q a < p ∧
          (∀ j : J, x j = cap j) ∧ C = ∑ j, cap j ∧
          0 < (p - JointComputeFactorChoice.unitCost q a) * C)) ∧
      (w * L + r * K + p * C
          = ComputeAugmentedProduction.Y A α γ K L C ∧
        Mh = γ * ComputeAugmentedProduction.Y A α γ K L C ∧
        cons + invG = w * L + r * K
          + (p - JointComputeFactorChoice.unitCost q a) * C ∧
        ComputeAugmentedProduction.rC A α γ K L C = p ∧
        0 < w ∧ 0 < r) ∧
      ∀ w' r' p' C' cons' invG' Mh' : ℝ, ∀ x' : J → ℝ,
        FactorPriceClearing A α γ K L q a cap w' r' p' C' cons'
            invG' Mh' x' →
        p = p' ∧ C = C' ∧ Mh = Mh' := by
  obtain ⟨w, r, p, C, cons, invG, Mh, x, hclear, -, -⟩ :=
    endogenous_clearing_exists A α γ K L q a cap hA hK hL hγ hγ1
      huc hcap hcapPos
  refine ⟨w, r, p, C, cons, invG, Mh, x, hclear,
    clearing_price_floor A α γ K L q a cap w r p C cons invG Mh x
      hA hK hL hγ hclear,
    clearing_regimes A α γ K L q a cap w r p C cons invG Mh x
      hA hK hL hγ hclear,
    clearing_identities A α γ K L q a cap w r p C cons invG Mh x
      hα hαγ hA hK hL hγ hγ1 hclear,
    fun w' r' p' C' cons' invG' Mh' x' h' =>
      clearing_price_unique A α γ K L q a cap w r p C cons invG Mh x
        w' r' p' C' cons' invG' Mh' x' hA hK hL hγ hγ1 huc hclear h'⟩

/-- **NEGATIVE.** No clearing below unit cost, none without
capacity (Stage 1320 composed). -/
theorem no_clearing_below_cost_NEGATIVE (A α γ K L : ℝ)
    (q a : κ → ℝ) (cap : J → ℝ)
    (hA : 0 < A) (hK : 0 < K) (hL : 0 < L) (hγ : 0 < γ) :
    (∀ w r p C cons invG Mh : ℝ, ∀ x : J → ℝ,
      p < JointComputeFactorChoice.unitCost q a →
      ¬ FactorPriceClearing A α γ K L q a cap w r p C cons invG
        Mh x) ∧
    ((∑ j, cap j) ≤ 0 → ∀ w r p C cons invG Mh : ℝ,
      ∀ x : J → ℝ,
      ¬ FactorPriceClearing A α γ K L q a cap w r p C cons invG
        Mh x) :=
  no_clearing_below_cost_or_capacity A α γ K L q a cap hA hK hL hγ

/-- **Non-vacuity witness.** Binding clearing at price `2`, unit
cost `1` (Stage 1320 `witness_clearing`). -/
theorem witness_concrete :
    FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 / 4 : ℝ))
        (1 / 4) (1 / 4) 2 (1 / 4) (1 / 2) (1 / 4) (1 / 2)
        (fun _ : Fin 1 => (1 / 4 : ℝ)) ∧ (1 : ℝ) < 2 :=
  ⟨witness_clearing.1, witness_clearing.2.1⟩


/-- **Strict witness.** The headline applied at `A = 2`,
`α = 1 / 4`, `γ = 1 / 2`, `K = L = 1`, unit input price and
requirement, and capacity `1 / 4`. The full headline conclusion
is stated, not a weakened form. -/
theorem headline_witness :
    ∃ w r p C cons invG Mh : ℝ, ∃ x : Fin 1 → ℝ,
      FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))
          w r p C cons invG Mh x ∧
        JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) ≤ p ∧
        ((p = JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) ∧ (p - JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) * C = 0 ∧
            C ≤ ∑ j, (fun _ : Fin 1 => (1 / 4 : ℝ)) j) ∨
          (JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) < p ∧ (∀ j : Fin 1, x j = (fun _ : Fin 1 => (1 / 4 : ℝ)) j) ∧
            C = ∑ j, (fun _ : Fin 1 => (1 / 4 : ℝ)) j ∧
            0 < (p - JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) * C)) ∧
        (w * 1 + r * 1 + p * C
            = ComputeAugmentedProduction.Y 2 (1 / 4) (1 / 2) 1 1 C ∧
          Mh = (1 / 2)
            * ComputeAugmentedProduction.Y 2 (1 / 4) (1 / 2) 1 1 C ∧
          cons + invG = w * 1 + r * 1 + (p - JointComputeFactorChoice.unitCost (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))) * C ∧
          ComputeAugmentedProduction.rC 2 (1 / 4) (1 / 2) 1 1 C
            = p ∧
          0 < w ∧ 0 < r) ∧
        ∀ w' r' p' C' cons' invG' Mh' : ℝ,
          ∀ x' : Fin 1 → ℝ,
            FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
                (fun _ : Fin 1 => (1 / 4 : ℝ)) w' r' p' C' cons' invG' Mh' x' →
              p = p' ∧ C = C' ∧ Mh = Mh' :=
  scarcity_clearing_exists 2 (1 / 4) (1 / 2) 1 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) one_pos one_pos
    (by norm_num) (by norm_num)
    (by rw [witness_unit_cost]; norm_num)
    (fun _ => by norm_num) (by simp)

/-- **Strict NEGATIVE: `hcapPos` dropped.** At the same
primitives with capacity `0` there is no clearing tuple at all,
so the headline existence leg fails. -/
theorem capacity_zero_drop_NEGATIVE :
    ¬ ∃ w r p C cons invG Mh : ℝ, ∃ x : Fin 1 → ℝ,
      FactorPriceClearing 2 (1 / 4) (1 / 2) 1 1 (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (0 : ℝ)) w r p C cons invG Mh x := by
  rintro ⟨w, r, p, C, cons, invG, Mh, x, hclear⟩
  exact (no_clearing_below_cost_NEGATIVE 2 (1 / 4) (1 / 2) 1 1
    (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (0 : ℝ))
    (by norm_num) one_pos one_pos (by norm_num)).2
    (by simp) w r p C cons invG Mh x hclear

end Scarcity1320Compose

#print axioms Scarcity1320Compose.scarcity_clearing_exists
#print axioms Scarcity1320Compose.no_clearing_below_cost_NEGATIVE
#print axioms Scarcity1320Compose.witness_concrete

#print axioms Scarcity1320Compose.headline_witness
#print axioms Scarcity1320Compose.capacity_zero_drop_NEGATIVE
