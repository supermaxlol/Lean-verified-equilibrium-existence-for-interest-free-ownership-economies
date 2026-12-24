/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ContingentOwnership
import BeliefPrices
import NegishiHetero
import OverlapHeteroExistence

/-!
# Existence of the stochastic multi-household equilibrium (Stage 1046)

**Status: PARTIAL.**

Households own shares `θ i > 0` of output (`∑ θ = 1`), share the belief `π` and have log
utility. Output in state `s` is `Y s > 0`, and the claim on state `s` costs `q s = π s / Y s`.

* `budget_exact`: the allocation `c s i = θ i Y s` costs each household exactly the value of its
  endowment share, `θ i`.
* `clears`: it exhausts output in every state.
* `equilibrium_efficient`: it maximises the `θ`-weighted expected log utility over every
  allocation that exhausts output (Stage 1045). So the equilibrium exists and is efficient.

Built on earlier stages: Stage 597 through Stage 1043 for different beliefs (`representative_597`,
reused there). Stage 749's `a3_hetero` (`a3_hetero_749`): an equilibrium with reserve income
exists for any numbers of households, issues and states, with heterogeneous beliefs and joint
failure allowed. Stage 490's `overlap_hetero_exists` (`overlap_490`): existence with
overlapping generations and heterogeneous households.

**Not claimed here.** Existence for the dynamic stochastic economy with production, saving and
many households at once. That is the open item of Stage 1028 with shocks added. Status of the
block goal: PARTIAL.
-/

namespace StochasticExistence

open Finset BigOperators

variable {I S : Type*} [Fintype I] [Fintype S]

omit [Fintype I] in
theorem budget_exact {θ : I → ℝ} {π Y : S → ℝ} (hπ : ∑ s, π s = 1) (hY : ∀ s, 0 < Y s) (i : I) :
    ∑ s, π s / Y s * (θ i * Y s) = θ i := by
  have : ∀ s, π s / Y s * (θ i * Y s) = θ i * π s := fun s => by
    field_simp [(hY s).ne']
  simp_rw [this, ← Finset.mul_sum, hπ, mul_one]

omit [Fintype S] in
theorem clears {θ : I → ℝ} (hθ : ∑ i, θ i = 1) (Y : S → ℝ) (s : S) :
    ∑ i, θ i * Y s = Y s := by
  rw [← Finset.sum_mul, hθ, one_mul]

theorem equilibrium_efficient {θ : I → ℝ} {π Y : S → ℝ} {c : S → I → ℝ} (hθ0 : ∀ i, 0 < θ i)
    (hθ : ∑ i, θ i = 1) (hπ : ∀ s, 0 ≤ π s) (hY0 : ∀ s, 0 < Y s) (hc : ∀ s i, 0 < c s i)
    (hY : ∀ s, ∑ i, c s i = Y s) :
    ∑ s, π s * ∑ i, θ i * Real.log (c s i) ≤
      ∑ s, π s * ∑ i, θ i * Real.log (θ i * Y s) := by
  have h := ContingentOwnership.risk_sharing_optimal hθ0 hπ hY0 hc hY
  simpa [hθ] using h

/-- Stage 749: the reserve-income equilibrium with heterogeneous beliefs exists. -/
alias a3_hetero_749 := NegishiHetero.a3_hetero
/-- Stage 490: overlapping generations with heterogeneous households. -/
alias overlap_490 := OverlapHeteroExistence.overlap_hetero_exists

/-- Composition (fix-brief alias round, PARTIAL integration):
`equilibrium_efficient` composed with Stage 749's `a3_hetero` (`a3_hetero_749`),
applied in the proof, not merely cited. `overlap_490` remains an alias not used
in proofs; that each household chooses `θ i Y s` at prices `π s / Y s`, and
existence with production, saving and shocks together, remain OPEN here. -/
theorem efficient_a3_composition {Hh J Sx : Type*} [Fintype Hh] [Fintype J]
    [Fintype Sx] [Nonempty Hh] [Nonempty J] {θA KA cA : J → ℝ}
    (hθA : ∀ j, 0 < θA j) (hKA : ∀ j, 0 < KA j) {πA : Hh → Sx → ℝ}
    (hπA : ∀ h s, 0 < πA h s) (hπA1 : ∀ h, ∑ s, πA h s = 1) {RA : Sx → J → ℝ}
    (hRA : ∀ s j, 0 ≤ RA s j) (hpayA : ∀ j, ∃ s, 0 < RA s j) {yA : Hh → ℝ}
    (hyA : ∀ h, 0 < yA h) {SA : Hh → ℝ} (hSA : ∀ h, 0 < SA h)
    {θ : I → ℝ} {π Y : S → ℝ} {c : S → I → ℝ} (hθ0 : ∀ i, 0 < θ i)
    (hθ : ∑ i, θ i = 1) (hπ : ∀ s, 0 ≤ π s) (hY0 : ∀ s, 0 < Y s)
    (hc : ∀ s i, 0 < c s i) (hY : ∀ s, ∑ i, c s i = Y s) :
    (∃ (w : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ), (∀ h, 0 < w h) ∧
        OverlapHeteroExistence.Feas KA u ∧ (∀ j, 0 < q j) ∧
        (∀ h j, IncomeMultiplier.resvY (πA h) RA (w h) (yA h) (u h) j ≤ q j) ∧
        (∀ h j, 0 < u h j → IncomeMultiplier.resvY (πA h) RA (w h) (yA h) (u h) j = q j) ∧
        (∀ j, ∑ h, u h j = OverlapHeteroExistence.supplyC (θA j) (KA j) (cA j) (q j)) ∧
        ∀ h, ∑ j, q j * u h j = SA h) ∧
      ∑ s, π s * ∑ i, θ i * Real.log (c s i) ≤
        ∑ s, π s * ∑ i, θ i * Real.log (θ i * Y s) :=
  ⟨a3_hetero_749 hθA hKA hπA hπA1 hRA hpayA hyA hSA,
    equilibrium_efficient hθ0 hθ hπ hY0 hc hY⟩

/-- Witness for `efficient_a3_composition`: one household, one issue, one state,
all weights, beliefs, returns and incomes `1`; locally two households with equal
weights `1 / 2`, one state with `π = 1`, output `2`, and the unequal allocation
`(1 / 2, 3 / 2)`. The statement lists all fourteen hypotheses and the full
conclusion, obtained by applying the composition. The last conjunct shows the
efficiency leg is strict here: the unequal allocation is worse than the
weighted split. -/
theorem efficient_a3_composition_witness :
    let θ : Fin 2 → ℝ := fun _ => 1 / 2
    let c : Fin 1 → Fin 2 → ℝ := fun _ i => if i = 0 then 1 / 2 else 3 / 2
    (∀ j : Fin 1, 0 < (fun _ => (1 : ℝ)) j) ∧
      (∀ h s : Fin 1, 0 < (fun _ _ => (1 : ℝ)) h s) ∧
      (∀ h : Fin 1, ∑ s : Fin 1, (fun _ _ => (1 : ℝ)) h s = 1) ∧
      (∀ s j : Fin 1, 0 ≤ (fun _ _ => (1 : ℝ)) s j) ∧
      (∀ j : Fin 1, ∃ s : Fin 1, 0 < (fun _ _ => (1 : ℝ)) s j) ∧
      (∀ i : Fin 2, 0 < θ i) ∧
      (∑ i : Fin 2, θ i = 1) ∧
      (∀ s : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) s) ∧
      (∀ s : Fin 1, 0 < (fun _ => (2 : ℝ)) s) ∧
      (∀ (s : Fin 1) (i : Fin 2), 0 < c s i) ∧
      (∀ s : Fin 1, ∑ i : Fin 2, c s i = (fun _ => (2 : ℝ)) s) ∧
      (∃ (w : Fin 1 → ℝ) (q : Fin 1 → ℝ) (u : Fin 1 → Fin 1 → ℝ),
        (∀ h, 0 < w h) ∧ OverlapHeteroExistence.Feas (fun _ : Fin 1 => (1 : ℝ)) u ∧
        (∀ j, 0 < q j) ∧
        (∀ h j, IncomeMultiplier.resvY ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) h)
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
          (w h) ((fun _ => (1 : ℝ)) h) (u h) j ≤ q j) ∧
        (∀ h j, 0 < u h j →
          IncomeMultiplier.resvY ((fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ)) h)
          (fun (_ : Fin 1) (_ : Fin 1) => (1 : ℝ))
            (w h) ((fun _ => (1 : ℝ)) h) (u h) j = q j) ∧
        (∀ j, ∑ h, u h j = OverlapHeteroExistence.supplyC ((fun _ => (1 : ℝ)) j)
          ((fun _ => (1 : ℝ)) j) ((fun _ => (1 : ℝ)) j) (q j)) ∧
        ∀ h, ∑ j, q j * u h j = (fun _ => (1 : ℝ)) h) ∧
      (∑ s : Fin 1, (fun _ => (1 : ℝ)) s *
          ∑ i : Fin 2, θ i * Real.log (c s i) ≤
        ∑ s : Fin 1, (fun _ => (1 : ℝ)) s *
          ∑ i : Fin 2, θ i * Real.log (θ i * (fun _ => (2 : ℝ)) s)) ∧
      ∑ s : Fin 1, (fun _ => (1 : ℝ)) s *
          ∑ i : Fin 2, θ i * Real.log (c s i) <
        ∑ s : Fin 1, (fun _ => (1 : ℝ)) s *
          ∑ i : Fin 2, θ i * Real.log (θ i * (fun _ => (2 : ℝ)) s) := by
  intro θ c
  have h1 : ∀ j : Fin 1, 0 < (fun _ => (1 : ℝ)) j := fun _ => by norm_num
  have hπA : ∀ h s : Fin 1, 0 < (fun _ _ => (1 : ℝ)) h s := fun _ _ => by norm_num
  have hπA1 : ∀ h : Fin 1, ∑ s : Fin 1, (fun _ _ => (1 : ℝ)) h s = 1 :=
    fun _ => by simp
  have hRA : ∀ s j : Fin 1, 0 ≤ (fun _ _ => (1 : ℝ)) s j := fun _ _ => by norm_num
  have hpayA : ∀ j : Fin 1, ∃ s : Fin 1, 0 < (fun _ _ => (1 : ℝ)) s j :=
    fun _ => ⟨0, by norm_num⟩
  have hθ0 : ∀ i : Fin 2, 0 < θ i := fun _ => by norm_num [θ]
  have hθ : ∑ i : Fin 2, θ i = 1 := by simp [θ]
  have hπ : ∀ s : Fin 1, 0 ≤ (fun _ => (1 : ℝ)) s := fun _ => by norm_num
  have hY0 : ∀ s : Fin 1, 0 < (fun _ => (2 : ℝ)) s := fun _ => by norm_num
  have hc : ∀ (s : Fin 1) (i : Fin 2), 0 < c s i := by
    intro s i; simp only [c]; split_ifs <;> norm_num
  have hY : ∀ s : Fin 1, ∑ i : Fin 2, c s i = (fun _ => (2 : ℝ)) s := by
    intro s; simp [c, Fin.sum_univ_two]; norm_num
  have hstrict : ∑ s : Fin 1, (fun _ => (1 : ℝ)) s *
          ∑ i : Fin 2, θ i * Real.log (c s i) <
        ∑ s : Fin 1, (fun _ => (1 : ℝ)) s *
          ∑ i : Fin 2, θ i * Real.log (θ i * (fun _ => (2 : ℝ)) s) := by
    simp only [θ, c, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_two, one_mul]
    norm_num
    have h3 : Real.log (1 / 2) + Real.log (3 / 2) < 0 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hcomp := efficient_a3_composition (cA := fun _ : Fin 1 => (1 : ℝ))
    h1 h1 hπA hπA1 hRA hpayA h1 h1 hθ0 hθ hπ hY0 hc hY
  exact ⟨h1, hπA, hπA1, hRA, hpayA, hθ0, hθ, hπ, hY0, hc, hY, hcomp.1, hcomp.2, hstrict⟩

/-- NEGATIVE for `efficient_a3_composition`: drop the named hypothesis `hY`
(consumption sums to output) and keep the other thirteen. In the one-household,
one-state model with `θ = π = 1` and output `1`, consumption `2` exceeds output,
and the efficiency leg would claim `log 2 ≤ log 1`, which is false. The full
conclusion is refuted over every model. -/
theorem efficient_a3_composition_NEGATIVE :
    ¬ ∀ (I S Hh J Sx : Type) [Fintype I] [Fintype S] [Fintype Hh] [Fintype J]
      [Fintype Sx] [Nonempty Hh] [Nonempty J] (θA KA cA : J → ℝ),
      (∀ j, 0 < θA j) → (∀ j, 0 < KA j) → ∀ (πA : Hh → Sx → ℝ),
      (∀ h s, 0 < πA h s) → (∀ h, ∑ s, πA h s = 1) → ∀ (RA : Sx → J → ℝ),
      (∀ s j, 0 ≤ RA s j) → (∀ j, ∃ s, 0 < RA s j) → ∀ (yA : Hh → ℝ),
      (∀ h, 0 < yA h) → ∀ (SA : Hh → ℝ), (∀ h, 0 < SA h) →
      ∀ (θ : I → ℝ) (π Y : S → ℝ) (c : S → I → ℝ), (∀ i, 0 < θ i) →
      ∑ i, θ i = 1 → (∀ s, 0 ≤ π s) → (∀ s, 0 < Y s) → (∀ s i, 0 < c s i) →
      (∃ (w : Hh → ℝ) (q : J → ℝ) (u : Hh → J → ℝ), (∀ h, 0 < w h) ∧
          OverlapHeteroExistence.Feas KA u ∧ (∀ j, 0 < q j) ∧
          (∀ h j, IncomeMultiplier.resvY (πA h) RA (w h) (yA h) (u h) j ≤ q j) ∧
          (∀ h j, 0 < u h j → IncomeMultiplier.resvY (πA h) RA (w h) (yA h) (u h) j = q j) ∧
          (∀ j, ∑ h, u h j = OverlapHeteroExistence.supplyC (θA j) (KA j) (cA j) (q j)) ∧
          ∀ h, ∑ j, q j * u h j = SA h) ∧
        ∑ s, π s * ∑ i, θ i * Real.log (c s i) ≤
          ∑ s, π s * ∑ i, θ i * Real.log (θ i * Y s) := by
  intro h
  have h1 := (h (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 1) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ => 1)
    (fun _ _ => by norm_num) (fun _ => by simp) (fun _ _ => 1) (fun _ _ => by norm_num)
    (fun _ => ⟨0, by norm_num⟩) (fun _ => 1) (fun _ => by norm_num) (fun _ => 1)
    (fun _ => by norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ _ => 2)
    (fun _ => by norm_num) (by simp) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ _ => by norm_num)).2
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, Real.log_one] at h1
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end StochasticExistence

#print axioms StochasticExistence.budget_exact
#print axioms StochasticExistence.clears
#print axioms StochasticExistence.equilibrium_efficient
#print axioms StochasticExistence.a3_hetero_749
#print axioms StochasticExistence.overlap_490
#print axioms StochasticExistence.efficient_a3_composition
#print axioms StochasticExistence.efficient_a3_composition_witness
#print axioms StochasticExistence.efficient_a3_composition_NEGATIVE
