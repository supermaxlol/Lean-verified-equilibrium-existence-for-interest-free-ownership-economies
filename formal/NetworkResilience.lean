/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ProductiveNetwork
import SupplyChainRisk

/-!
# Network resilience (Stage 1078)

A productive network `A` serves final demand `c` with the gross output `x = A x + c` of
Stage 1070.

* `output_mono_demand`: if demand rises in every good, gross output rises in every good. A demand
  shock moves output in its own direction everywhere; it never sets off a fall elsewhere.
* `demand_drop_bounded`: after a fall in demand, output stays non-negative and never rises.
* `output_mono_technology`: if a productive technology `A'` needs at least as much of every
  input as `A`, it needs at least as much gross output to serve the same demand. An input-supply
  shock that raises requirements raises gross output needs everywhere.
* `unproductive_fails` (NEGATIVE): if a shock makes some row vector `q` have `q A ≥ q` with
  `q · c > 0`, no output serves the demand at all.

**Built on earlier stages.** Uniqueness and the fixed-point lemma are Stage 1070. The failure
side is Stage 876 (`no_output_876`). Ownership chains never default while debt chains pass
shortfalls on (Stage 1076, `own_reaches_1076`, `debt_cut_off_1076`).

**Not claimed here.** No quantity bound on the size of the response, no rerouting of inputs,
fixed coefficients.
-/

noncomputable section
open scoped BigOperators

namespace NetworkResilience

open SelfReproduction

variable {G : Type*} [Fintype G]

theorem output_mono_demand {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c c' x x' : G → ℝ} (hcc : ∀ g, c g ≤ c' g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    x g ≤ x' g := by
  have := ProductiveNetwork.fixed_nonpos hA hP (d := fun h => x h - x' h) (fun h => by
    rw [ProductiveNetwork.mulVec_sub, hx h, hx' h]
    have := hcc h
    rw [← hx h, ← hx' h] at *
    linarith [hx h, hx' h]) g
  linarith

theorem demand_drop_bounded {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j) (hP : Productive A)
    {c c' x x' : G → ℝ} (hc' : ∀ g, 0 ≤ c' g) (hcc : ∀ g, c' g ≤ c g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g) (g : G) :
    0 ≤ x' g ∧ x' g ≤ x g := by
  refine ⟨?_, output_mono_demand hA hP hcc hx' hx g⟩
  obtain ⟨y, hy0, hy⟩ := leontief_solution hA hP hc'
  rw [ProductiveNetwork.leontief_unique hA hP hx' hy]
  exact hy0 g

theorem output_mono_technology {A A' : G → G → ℝ} (hA' : ∀ g j, 0 ≤ A' g j)
    (hP' : Productive A') (hAA : ∀ g j, A g j ≤ A' g j)
    {c x x' : G → ℝ} (hx0 : ∀ g, 0 ≤ x g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A' x' g + c g) (g : G) :
    x g ≤ x' g := by
  have hle : ∀ h, mulVec A x h ≤ mulVec A' x h := fun h =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAA h j) (hx0 j)
  have := ProductiveNetwork.fixed_nonpos hA' hP' (d := fun h => x h - x' h) (fun h => by
    rw [ProductiveNetwork.mulVec_sub]
    have e1 := hx h
    have e2 := hx' h
    have e3 := hle h
    linarith) g
  linarith

/-- **NEGATIVE.** -/
theorem unproductive_fails {A : G → G → ℝ} {q c : G → ℝ}
    (hqA : ∀ j, q j ≤ vecMul q A j) (hqc : 0 < ∑ g, q g * c g) :
    ¬ ∃ x : G → ℝ, (∀ g, 0 ≤ x g) ∧ ∀ g, x g = mulVec A x g + c g :=
  no_reproduction hqA hqc

alias no_output_876 := SelfReproduction.no_reproduction
alias own_reaches_1076 := SupplyChainRisk.own_reaches
alias debt_cut_off_1076 := SupplyChainRisk.debt_cut_off

/-- Composition (fix-brief alias round, PARTIAL integration):
`output_mono_demand` composed with Stage 1076's `own_reaches`
(`own_reaches_1076`), applied in the proof, not merely cited: a demand rise
raises gross output while positive ownership shares keep every downstream
enterprise receiving something. The target of `no_output_876` is already
applied inside `unproductive_fails` under its original name;
`debt_cut_off_1076` remains an alias not used in proofs. No quantity bound
or rerouting is claimed. -/
theorem output_mono_demand_composition {A : G → G → ℝ} (hA : ∀ g j, 0 ≤ A g j)
    (hP : Productive A) {c c' x x' : G → ℝ} (hcc : ∀ g, c g ≤ c' g)
    (hx : ∀ g, x g = mulVec A x g + c g) (hx' : ∀ g, x' g = mulVec A x' g + c' g)
    {Y a : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 < a k) (hY0 : 0 < Y 0)
    (g : G) :
    x g ≤ x' g ∧ ∀ k, 0 < DebtCascade.pO Y a (k + 1) :=
  ⟨output_mono_demand hA hP hcc hx hx' g, own_reaches_1076 hY ha hY0⟩

/-- Witness for `output_mono_demand_composition`: one good with input
coefficient `1 / 2`, demand rising from `1` to `2` (gross output from `2`
to `4`), and an ownership chain with revenue `1` and share `1 / 2` at every
enterprise; hypotheses checked and the composition applied. -/
theorem output_mono_demand_composition_witness :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    (∀ g : Fin 1, (fun _ => (1 : ℝ)) g ≤ (fun _ => (2 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ => (2 : ℝ)) g =
      mulVec (fun _ _ => (1 / 2 : ℝ)) (fun _ => (2 : ℝ)) g + (fun _ => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ => (4 : ℝ)) g =
      mulVec (fun _ _ => (1 / 2 : ℝ)) (fun _ => (4 : ℝ)) g + (fun _ => (2 : ℝ)) g) ∧
    (∀ k : ℕ, 0 ≤ (fun _ => (1 : ℝ)) k) ∧
    (∀ k : ℕ, 0 < (fun _ => (1 / 2 : ℝ)) k) ∧
    0 < (fun _ => (1 : ℝ)) 0 ∧
    ((fun _ => (2 : ℝ)) 0 ≤ (fun _ => (4 : ℝ)) 0 ∧
      ∀ k : ℕ, 0 < DebtCascade.pO (fun _ => (1 : ℝ)) (fun _ => (1 / 2 : ℝ)) (k + 1)) := by
  have hP : Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) :=
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩
  refine ⟨fun _ _ => by norm_num, hP, fun _ => by norm_num,
    fun g => by norm_num [mulVec, Fin.sum_univ_one],
    fun g => by norm_num [mulVec, Fin.sum_univ_one],
    fun _ => by norm_num, fun _ => by norm_num, by norm_num, ?_⟩
  exact output_mono_demand_composition (A := fun _ _ => (1 / 2 : ℝ))
    (c := fun _ => (1 : ℝ)) (c' := fun _ => (2 : ℝ)) (x := fun _ => (2 : ℝ))
    (x' := fun _ => (4 : ℝ)) (Y := fun _ => (1 : ℝ)) (a := fun _ => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) hP
    (fun _ => by norm_num) (fun g => by norm_num [mulVec, Fin.sum_univ_one])
    (fun g => by norm_num [mulVec, Fin.sum_univ_one]) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num) 0

/-- NEGATIVE for `output_mono_demand_composition`: dropping the named
hypothesis `hcc` (`∀ g, c g ≤ c' g`) breaks the output conclusion in the
same one-good model: with coefficient `1 / 2`, demand falling from `2` to
`1` takes gross output from `4` to `2`, so output does not rise. The
productivity, fixed-point and ownership-chain hypotheses are retained. -/
theorem output_mono_demand_composition_NEGATIVE :
    (∀ g j : Fin 1, 0 ≤ (fun _ _ => (1 / 2 : ℝ)) g j) ∧
    Productive (fun _ _ : Fin 1 => (1 / 2 : ℝ)) ∧
    ¬ (∀ g : Fin 1, (fun _ => (2 : ℝ)) g ≤ (fun _ => (1 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ => (4 : ℝ)) g =
      mulVec (fun _ _ => (1 / 2 : ℝ)) (fun _ => (4 : ℝ)) g + (fun _ => (2 : ℝ)) g) ∧
    (∀ g : Fin 1, (fun _ => (2 : ℝ)) g =
      mulVec (fun _ _ => (1 / 2 : ℝ)) (fun _ => (2 : ℝ)) g + (fun _ => (1 : ℝ)) g) ∧
    (∀ k : ℕ, 0 ≤ (fun _ => (1 : ℝ)) k) ∧
    (∀ k : ℕ, 0 < (fun _ => (1 / 2 : ℝ)) k) ∧
    0 < (fun _ => (1 : ℝ)) 0 ∧
    ¬ (fun _ => (4 : ℝ)) 0 ≤ (fun _ => (2 : ℝ)) 0 := by
  refine ⟨fun _ _ => by norm_num,
    ⟨fun _ => 1, fun _ => one_pos, fun g => by
      simp only [mulVec, Fin.sum_univ_one]
      norm_num⟩,
    fun h => by have h0 := h 0; norm_num at h0,
    fun g => by norm_num [mulVec, Fin.sum_univ_one],
    fun g => by norm_num [mulVec, Fin.sum_univ_one],
    fun _ => by norm_num, fun _ => by norm_num, by norm_num, by norm_num⟩

end NetworkResilience

#print axioms NetworkResilience.output_mono_demand
#print axioms NetworkResilience.demand_drop_bounded
#print axioms NetworkResilience.output_mono_technology
#print axioms NetworkResilience.unproductive_fails
#print axioms NetworkResilience.no_output_876
#print axioms NetworkResilience.own_reaches_1076
#print axioms NetworkResilience.debt_cut_off_1076
#print axioms NetworkResilience.output_mono_demand_composition
#print axioms NetworkResilience.output_mono_demand_composition_witness
#print axioms NetworkResilience.output_mono_demand_composition_NEGATIVE
