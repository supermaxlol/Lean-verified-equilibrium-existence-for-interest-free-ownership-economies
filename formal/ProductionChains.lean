/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import MultiIssueEquilibrium
import JointProduction

/-!
# Equilibrium across production chains (Stage 1071)

A chain has `n` tiers. Each tier uses `a` units of the tier above per unit it makes, with
`0 ≤ a < 1`. To deliver final output `y`, tier `t` (counted upstream from the final tier) must
make `a ^ t * y`.

* `tier_total`: total gross output along the chain is `y (1 - a ^ n) / (1 - a)`.
* `chain_bounded`: however long the chain, total gross output is at most `y / (1 - a)`.
* `chain_tendsto`: as the chain lengthens, total gross output tends to `y / (1 - a)`.
* `deep_chain_unbounded` (NEGATIVE): with `a = 1` the requirement grows without bound, so an
  unproductive chain cannot be sustained at any positive final output.

**Built on earlier stages.** Joint equilibrium of production and ownership demand for one issue
is Stage 408 (`joint_408`), and for every date Stage 408's `joint_every_date`
(`joint_dates_408`). Several issues clear at once by Stage 414 (`multi_issue_414`). The tier
arithmetic is new here.

**Not claimed here.** A single linear chain with one coefficient; no branching, no price
formation between tiers beyond the earlier stages.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace ProductionChains

/-- Total gross output along a chain of `n` tiers. -/
def total (a y : ℝ) (n : ℕ) : ℝ := ∑ t ∈ Finset.range n, a ^ t * y

theorem tier_total {a y : ℝ} (ha : a < 1) (n : ℕ) :
    total a y n = y * (1 - a ^ n) / (1 - a) := by
  have h1 : (1 - a) ≠ 0 := by linarith
  unfold total
  rw [← Finset.sum_mul, eq_div_iff h1]
  have := geom_sum_mul a n
  linear_combination (-y) * this

theorem chain_bounded {a y : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) (hy : 0 ≤ y) (n : ℕ) :
    total a y n ≤ y / (1 - a) := by
  rw [tier_total ha]
  have h1 : 0 < 1 - a := by linarith
  apply div_le_div_of_nonneg_right _ h1.le
  have : 0 ≤ a ^ n := pow_nonneg ha0 n
  nlinarith

theorem chain_tendsto {a y : ℝ} (ha0 : 0 ≤ a) (ha : a < 1) :
    Tendsto (fun n => total a y n) atTop (𝓝 (y / (1 - a))) := by
  have hp : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha
  have : Tendsto (fun n : ℕ => y * (1 - a ^ n) / (1 - a)) atTop (𝓝 (y * (1 - 0) / (1 - a))) :=
    ((hp.const_sub 1).const_mul y).div_const _
  simp only [sub_zero, mul_one] at this
  exact this.congr fun n => (tier_total ha n).symm

/-- **NEGATIVE.** With `a = 1` every tier makes `y`, so total output is `n y`. -/
theorem deep_chain_unbounded {y : ℝ} (hy : 0 < y) (B : ℝ) : ∃ n, B < total 1 y n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (B / y)
  refine ⟨n, ?_⟩
  unfold total
  simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [div_lt_iff₀ hy] at hn

alias joint_408 := JointProduction.joint_exists
alias joint_dates_408 := JointProduction.joint_every_date
alias multi_issue_414 := MultiIssueEquilibrium.multi_issue_exists

/-- Composition (fix-brief alias round, PARTIAL integration): `chain_bounded`
composed with Stage 414's `multi_issue_exists` (`multi_issue_414`), applied
in the proof, not merely cited. `joint_408` and `joint_dates_408` remain
aliases not used in proofs. -/
theorem chain_bounded_composition {J : Type*} [Fintype J] {a y : ℝ}
    (ha0 : 0 ≤ a) (ha : a < 1) (hy : 0 ≤ y) (n : ℕ)
    (θ K : J → ℝ) (hθ : ∀ j, 0 < θ j) (hK : ∀ j, 0 < K j)
    (lo hi : J → ℝ) (hlo0 : ∀ j, 0 < lo j) (hlh : lo ≤ hi) (W : ℝ)
    (D : (J → ℝ) → J → ℝ)
    (hD : ∀ j, ContinuousOn (fun q => D q j) (Set.Icc lo hi))
    (hbudget : ∀ q ∈ Set.Icc lo hi, ∀ j, q j * D q j ≤ W)
    (hlow : ∀ q ∈ Set.Icc lo hi, ∀ j, q j = lo j →
      JointProduction.supplyAt (θ j) (K j) (lo j) ≤ D q j)
    (hhigh : ∀ j, W ≤ hi j * JointProduction.supplyAt (θ j) (K j) (hi j)) :
    total a y n ≤ y / (1 - a) ∧
      ∃ q ∈ Set.Icc lo hi, MultiIssueEquilibrium.MultiJoint θ K D q :=
  ⟨chain_bounded ha0 ha hy n,
    multi_issue_414 θ K hθ hK lo hi hlo0 hlh W D hD hbudget hlow hhigh⟩

/-- Witness for `chain_bounded_composition`: a three-tier chain with
coefficient `1 / 2` and final output `2`, and one issue with technology `1`,
capacity `10`, price band `[1, 2]`, budget `4` and constant demand `2`;
hypotheses checked and the composition applied. -/
theorem chain_bounded_composition_witness :
    (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) ≤ 2 ∧
      (∀ j : Fin 1, 0 < (fun _ => (1 : ℝ)) j) ∧
      (∀ j : Fin 1, 0 < (fun _ => (10 : ℝ)) j) ∧
      (∀ j : Fin 1, 0 < (fun _ => (1 : ℝ)) j) ∧
      (fun _ : Fin 1 => (1 : ℝ)) ≤ (fun _ => 2) ∧
      (∀ j : Fin 1, ContinuousOn (fun q : Fin 1 → ℝ => (fun _ _ => (2 : ℝ)) q j)
        (Set.Icc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2))) ∧
      (∀ q ∈ Set.Icc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2), ∀ j,
        q j * (fun _ _ => (2 : ℝ)) q j ≤ 4) ∧
      (∀ q ∈ Set.Icc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2), ∀ j,
        q j = (fun _ => (1 : ℝ)) j →
          JointProduction.supplyAt ((fun _ => (1 : ℝ)) j)
            ((fun _ => (10 : ℝ)) j) ((fun _ => (1 : ℝ)) j) ≤
            (fun _ _ => (2 : ℝ)) q j) ∧
      (∀ j : Fin 1, (4 : ℝ) ≤ (fun _ => (2 : ℝ)) j *
        JointProduction.supplyAt ((fun _ => (1 : ℝ)) j)
          ((fun _ => (10 : ℝ)) j) ((fun _ => (2 : ℝ)) j)) ∧
      total (1 / 2) 2 3 ≤ 2 / (1 - 1 / 2) ∧
      ∃ q ∈ Set.Icc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2),
        MultiIssueEquilibrium.MultiJoint (fun _ => 1) (fun _ => 10)
          (fun _ _ => 2) q := by
  have hbudget : ∀ q ∈ Set.Icc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2),
      ∀ j, q j * (fun _ _ => (2 : ℝ)) q j ≤ 4 := by
    intro q hq j
    have hj := hq.2 j
    simp only at hj ⊢
    linarith
  have hlow : ∀ q ∈ Set.Icc (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2), ∀ j,
      q j = (fun _ => (1 : ℝ)) j →
        JointProduction.supplyAt ((fun _ => (1 : ℝ)) j)
          ((fun _ => (10 : ℝ)) j) ((fun _ => (1 : ℝ)) j) ≤
          (fun _ _ => (2 : ℝ)) q j := by
    intro q _ j _
    norm_num [JointProduction.supplyAt]
  have hhigh : ∀ j : Fin 1, (4 : ℝ) ≤ (fun _ => (2 : ℝ)) j *
      JointProduction.supplyAt ((fun _ => (1 : ℝ)) j)
        ((fun _ => (10 : ℝ)) j) ((fun _ => (2 : ℝ)) j) := by
    intro j
    norm_num [JointProduction.supplyAt]
  exact ⟨by norm_num, by norm_num, by norm_num, fun _ => by norm_num,
    fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num,
    fun _ => continuousOn_const, hbudget, hlow, hhigh,
    chain_bounded_composition (by norm_num) (by norm_num) (by norm_num) 3
      (fun _ => 1) (fun _ => 10) (fun _ => by norm_num)
      (fun _ => by norm_num) (fun _ => 1) (fun _ => 2)
      (fun _ => by norm_num) (fun _ => by norm_num) 4 (fun _ _ => 2)
      (fun _ => continuousOn_const) hbudget hlow hhigh⟩

/-- NEGATIVE for `chain_bounded_composition`: dropping the named hypothesis
`ha` (`a < 1`) breaks the chain bound in the same model: with coefficient
`2`, final output `1` and two tiers, total gross output is `3`, above the
bound `1 / (1 - 2) = -1`. -/
theorem chain_bounded_composition_NEGATIVE :
    (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ ¬ total 2 1 2 ≤ 1 / (1 - 2) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [total, Finset.sum_range_succ]

end ProductionChains

#print axioms ProductionChains.tier_total
#print axioms ProductionChains.chain_bounded
#print axioms ProductionChains.chain_tendsto
#print axioms ProductionChains.deep_chain_unbounded
#print axioms ProductionChains.joint_408
#print axioms ProductionChains.joint_dates_408
#print axioms ProductionChains.multi_issue_414
#print axioms ProductionChains.chain_bounded_composition
#print axioms ProductionChains.chain_bounded_composition_witness
#print axioms ProductionChains.chain_bounded_composition_NEGATIVE
