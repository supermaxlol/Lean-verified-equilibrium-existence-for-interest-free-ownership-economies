/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import ManySaverConverge
import ManySaverOrder

/-!
# Households that save by patience: the share path converges, ordered by patience (Stage 992)

**Status: PROVED.**

Stage 885 showed that a log saver with patience `β_i` carries the fraction `β_i` of its total
wealth into the next date, and it put that rule on one path with issuance: the joint path
`s ↦ issue(β s / Σ β s)`. It proved that a stationary split exists. It left uniqueness and
convergence open. Stage 909 showed that this joint path is the many-saver map of Stages 984 to 990
with saving fractions `κ = β`. So those stages apply.

Assume `γ > 0`, `0 ≤ λ < 1` and `β_i > 0` for every household.

* `joint_eq_path`: the joint path of Stage 885 is the many-saver path with `κ = β`.
* `joint_converges`: there is exactly one stationary split, and the joint path converges to it
  from every starting split on the simplex, including splits where some households hold nothing.
* `joint_rate`: the distance falls geometrically, with the factor `ρ < 1` of Stage 986.
* `patience_order`: in the limit, a strictly more patient household holds a strictly larger
  share. Equally patient households hold equal shares (`patience_tie`).
* `limit_floor`: in the limit every household holds at least `(1 - λ)γ/n/(1 + γ) > 0`, however
  impatient it is.

So with the saving rule that log utility gives, ownership does not concentrate on the most
patient household. It settles at one split, ordered by patience, with a positive floor for
everyone.

**Not claimed here.** Stage 885 also showed that this rule can require borrowing against future
grants. The path with the no-borrowing limit binding is Stage 993. Utility other than log, where
the saving fraction depends on returns, is not covered.
-/

noncomputable section
open scoped BigOperators
open Finset Filter Topology

namespace PatienceConverge
open VotedOwnership ConstrainedShares ManySaverReduce ManySaverMap ManySaverInvariant
  ManySaverRatio ManySaverConverge

variable {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem joint_eq_path (γ lam : ℝ) (β s0 : I → ℝ) (t : ℕ) :
    GrantSaving.jointPath γ lam β s0 t = path γ lam β s0 t :=
  (unconstrained_is_special γ lam β s0 t).symm

theorem joint_converges (γ lam : ℝ) (β : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam) (hl1 : lam < 1)
    (hβ : ∀ i, 0 < β i) :
    ∃! ss : I → ℝ, Simplex ss ∧ stepK γ lam β ss = ss ∧
      ∀ s0 : I → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath γ lam β s0 t i) atTop (𝓝 (ss i)) := by
  obtain ⟨ss, ⟨hss, hf, hc⟩, hu⟩ := converges_unique γ lam β hγ hl0 hl1 hβ
  refine ⟨ss, ⟨hss, hf, fun s0 hs0 i => ?_⟩, fun s' h' => hu s' ⟨h'.1, h'.2.1, ?_⟩⟩
  · simpa only [joint_eq_path] using hc s0 hs0 i
  · intro s0 hs0 i
    simpa only [joint_eq_path] using h'.2.2 s0 hs0 i

theorem joint_rate (γ lam : ℝ) (β ss s0 : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ i, 0 < β i) (hss : Simplex ss) (hf : stepK γ lam β ss = ss)
    (hs0 : Simplex s0) (t : ℕ) (i : I) :
    |GrantSaving.jointPath γ lam β s0 (t + 1) i - ss i| ≤
      rate γ lam β (∑ j, β j * ss j) ^ t * (1 / (cc I γ lam / (1 + γ)) ^ 2 - 1) * ss i := by
  rw [joint_eq_path]
  exact global_rate γ lam β ss s0 hγ hl0 hl1 hβ hss hf hs0 t i

theorem patience_order (γ lam : ℝ) (β ss : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ i, 0 < β i) (hss : Simplex ss) (hf : stepK γ lam β ss = ss)
    (i j : I) (hij : β i < β j) : ss i < ss j :=
  ManySaverOrder.order γ lam β ss hγ hl0 hl1 hβ hss hf i j hij

theorem patience_tie (γ lam : ℝ) (β ss : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ i, 0 < β i) (hss : Simplex ss) (hf : stepK γ lam β ss = ss)
    (i j : I) (hij : β i = β j) : ss i = ss j :=
  ManySaverOrder.equal_save γ lam β ss hγ hl0 hl1 hβ hss hf i j hij

theorem limit_floor (γ lam : ℝ) (β ss : I → ℝ) (hγ : 0 < γ) (hl0 : 0 ≤ lam)
    (hl1 : lam < 1) (hβ : ∀ i, 0 < β i) (hss : Simplex ss) (hf : stepK γ lam β ss = ss)
    (i : I) : 0 < cc I γ lam / (1 + γ) ∧ cc I γ lam / (1 + γ) ≤ ss i :=
  ⟨div_pos (cc_pos γ lam hγ hl1) (by linarith),
    fixed_floor γ lam β ss hγ.le hl0 hβ hss hf i⟩


/-- Concrete witness. Two households with patience `![2, 1]`, issuance
growth `γ = 1` and equal-sharing weight `λ = 0`: by `joint_converges`
there is exactly one stationary split and the joint path converges to
it from every starting split on the simplex. -/
theorem joint_converges_witness :
    ∃! ss : Fin 2 → ℝ, Simplex ss ∧ stepK 1 0 ![2, 1] ss = ss ∧
      ∀ s0 : Fin 2 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath 1 0 ![2, 1] s0 t i) atTop (𝓝 (ss i)) :=
  joint_converges 1 0 ![2, 1] (by norm_num) (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num)

/-- NEGATIVE. Drop the named hypothesis `hl1` (`lam < 1`) in the same
model, taking purely pro-rata issuance `λ = 1` instead: the joint path
then stays at its starting split, so it cannot converge to one split
from both `![1, 0]` and `![0, 1]`, and the `joint_converges`
conclusion fails. -/
theorem joint_converges_NEGATIVE :
    ¬ ∃! ss : Fin 2 → ℝ, Simplex ss ∧ stepK 1 1 ![2, 1] ss = ss ∧
      ∀ s0 : Fin 2 → ℝ, Simplex s0 → ∀ i,
        Tendsto (fun t => GrantSaving.jointPath 1 1 ![2, 1] s0 t i) atTop (𝓝 (ss i)) := by
  have hpath : ∀ s : Fin 2 → ℝ, s = ![1, 0] ∨ s = ![0, 1] → ∀ t : ℕ,
      GrantSaving.jointPath 1 1 ![2, 1] s t = s := by
    intro s hs t
    rw [joint_eq_path]
    induction t with
    | zero => rfl
    | succ n ih =>
      show stepK 1 1 ![2, 1] (path 1 1 ![2, 1] s n) = s
      rw [ih]
      rcases hs with rfl | rfl
      · funext i
        fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
      · funext i
        fin_cases i <;> norm_num [stepK, saveStep, VotedOwnership.issue, Fin.sum_univ_two]
  rintro ⟨ss, ⟨-, -, hconv⟩, -⟩
  have hs1 : Simplex ![1, 0] :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hs2 : Simplex ![0, 1] :=
    ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hconst1 : Tendsto (fun t : ℕ => GrantSaving.jointPath 1 1 ![2, 1] ![1, 0] t 0)
      atTop (𝓝 1) := by
    have heq : (fun t : ℕ => GrantSaving.jointPath 1 1 ![2, 1] ![1, 0] t 0) =
        fun _ : ℕ => (1 : ℝ) := by
      funext t
      rw [hpath ![1, 0] (Or.inl rfl) t]
      norm_num
    rw [heq]
    exact tendsto_const_nhds
  have hconst2 : Tendsto (fun t : ℕ => GrantSaving.jointPath 1 1 ![2, 1] ![0, 1] t 0)
      atTop (𝓝 0) := by
    have heq : (fun t : ℕ => GrantSaving.jointPath 1 1 ![2, 1] ![0, 1] t 0) =
        fun _ : ℕ => (0 : ℝ) := by
      funext t
      rw [hpath ![0, 1] (Or.inr rfl) t]
      norm_num
    rw [heq]
    exact tendsto_const_nhds
  have h1 : ss 0 = 1 := tendsto_nhds_unique (hconv ![1, 0] hs1 0) hconst1
  have h2 : ss 0 = 0 := tendsto_nhds_unique (hconv ![0, 1] hs2 0) hconst2
  rw [h2] at h1
  norm_num at h1

end PatienceConverge

#print axioms PatienceConverge.joint_eq_path
#print axioms PatienceConverge.joint_converges
#print axioms PatienceConverge.joint_rate
#print axioms PatienceConverge.patience_order
#print axioms PatienceConverge.patience_tie
#print axioms PatienceConverge.limit_floor
#print axioms PatienceConverge.joint_converges_witness
#print axioms PatienceConverge.joint_converges_NEGATIVE
