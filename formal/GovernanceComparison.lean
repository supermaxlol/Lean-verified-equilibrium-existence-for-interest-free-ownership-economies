/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GovernanceWelfare
import ConstitutionEquilibrium

/-!
# Comparing governance systems (Stage 1088)

**Status: PROVED.**

A payout `T` is shared among `N` holders with ownership shares `x` (summing to one) by a mixed
rule: a part `1 - μ` pro rata and a part `μ` equally, `μ ∈ [0, 1]`.

* `mix_total`: every rule in the family pays out exactly `T`.
* `mix_floor`: every holder gets at least `μ T / N`.
* `mix_gap`: the difference between two holders is `(1 - μ) T` times the difference in their
  shares. This is the reward for holding more.
* `mix_tradeoff` (NEGATIVE): the guaranteed floor per holder times `N`, plus the reward rate,
  is always `T`. A rule cannot raise both.

**Built on earlier stages.** Pure pro-rata and pure equal payouts are the two ends (Stage 432,
`pro_rata_not_utilitarian_432`, `equal_violates_rights_432`, `full_payout_432`). A constitution
setting these rules together exists (Stage 806, `constitution_806`).

**Not claimed here.** Which `μ` is best; that depends on welfare weights this stage does not fix.
-/

noncomputable section
open scoped BigOperators

namespace GovernanceComparison

variable {ι : Type*} [Fintype ι]

def mix (μ T : ℝ) (x : ι → ℝ) (i : ι) : ℝ := (1 - μ) * T * x i + μ * T / Fintype.card ι

theorem mix_total [Nonempty ι] {x : ι → ℝ} (hx : ∑ i, x i = 1) (μ T : ℝ) :
    ∑ i, mix μ T x i = T := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold mix
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp; ring

theorem mix_floor {μ T : ℝ} (hμ : μ ≤ 1) (hT : 0 ≤ T) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i : ι) :
    μ * T / Fintype.card ι ≤ mix μ T x i := by
  unfold mix
  have : 0 ≤ (1 - μ) * T * x i := mul_nonneg (mul_nonneg (by linarith) hT) (hx i)
  linarith

theorem mix_gap (μ T : ℝ) (x : ι → ℝ) (i j : ι) :
    mix μ T x i - mix μ T x j = (1 - μ) * T * (x i - x j) := by
  unfold mix; ring

/-- **NEGATIVE.** -/
theorem mix_tradeoff [Nonempty ι] (μ T : ℝ) :
    (Fintype.card ι : ℝ) * (μ * T / Fintype.card ι) + (1 - μ) * T = T := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp; ring

alias pro_rata_not_utilitarian_432 := GovernanceWelfare.pro_rata_not_utilitarian
alias equal_violates_rights_432 := GovernanceWelfare.equal_violates_rights
alias full_payout_432 := GovernanceWelfare.full_payout_pareto
alias constitution_806 := ConstitutionEquilibrium.constitution_exists

/-- Connect witness (Stage 1088): `mix_total` and `mix_floor` at `μ = 1 / 2`,
payout `10`, shares `![1, 0]`: the mix pays `10` in total and the
zero-share household receives the floor `5 / 2`. -/
theorem witness_mix_total :
    (∑ i, mix (1 / 2) 10 ![1, 0] i) = 10 ∧ mix (1 / 2) 10 ![1, 0] 1 = 5 / 2 := by
  refine ⟨mix_total (by norm_num [Fin.sum_univ_two]) _ _, by norm_num [mix]⟩

/-- Connect NEGATIVE (Stage 1088): dropping the named hypothesis `hx`
(shares sum to one) in the same model breaks `mix_total`: shares `![1, 1]`
pay out `15`, not `10`. -/
theorem mix_total_NEGATIVE : ¬ (∑ i, mix (1 / 2) 10 ![1, 1] i) = 10 := by
  norm_num [mix, Fin.sum_univ_two]

/-- Composition (fix-brief alias round, PARTIAL integration): `mix_total` composed
with Stage 432's `pro_rata_not_utilitarian` (`pro_rata_not_utilitarian_432`), applied
in the proof, not merely cited. `equal_violates_rights_432`, `full_payout_432` and
`constitution_806` remain aliases not used in proofs. -/
theorem mix_pro_rata_composition [Nonempty ι] {x : ι → ℝ} (hx : ∑ i, x i = 1)
    (μ T : ℝ) :
    (∑ i, mix μ T x i = T) ∧
      ∑ i, Real.log (GovernanceWelfare.b2 i +
          GovernanceWelfare.proRata 2 GovernanceWelfare.x2 i) <
        ∑ i, Real.log (GovernanceWelfare.b2 i + GovernanceWelfare.equalRule 2 i) :=
  ⟨mix_total hx μ T, pro_rata_not_utilitarian_432⟩

/-- Witness for `mix_pro_rata_composition` at shares `![1, 0]`, `μ = 1 / 2`, payout
`10`; the hypothesis is checked and the composition applied. -/
theorem mix_pro_rata_composition_witness :
    (∑ i : Fin 2, ![1, 0] i = 1) ∧ (∑ i : Fin 2, mix (1 / 2) 10 ![1, 0] i = 10) ∧
      ∑ i, Real.log (GovernanceWelfare.b2 i +
          GovernanceWelfare.proRata 2 GovernanceWelfare.x2 i) <
        ∑ i, Real.log (GovernanceWelfare.b2 i + GovernanceWelfare.equalRule 2 i) := by
  refine ⟨by norm_num [Fin.sum_univ_two], ?_⟩
  exact mix_pro_rata_composition (by norm_num [Fin.sum_univ_two]) (1 / 2) 10

/-- NEGATIVE for `mix_pro_rata_composition`: dropping the named hypothesis `hx`
(shares sum to one) breaks `mix_total`: shares `![1, 1]` pay out `15`, not `10`. -/
theorem mix_pro_rata_composition_NEGATIVE :
    ¬ ∀ (x : Fin 2 → ℝ) (μ T : ℝ),
      (∑ i, mix μ T x i = T) ∧
        ∑ i, Real.log (GovernanceWelfare.b2 i +
            GovernanceWelfare.proRata 2 GovernanceWelfare.x2 i) <
          ∑ i, Real.log (GovernanceWelfare.b2 i + GovernanceWelfare.equalRule 2 i) := by
  intro h
  have h1 := (h ![1, 1] (1 / 2) 10).1
  norm_num [mix, Fin.sum_univ_two] at h1

end GovernanceComparison

#print axioms GovernanceComparison.mix_total
#print axioms GovernanceComparison.mix_floor
#print axioms GovernanceComparison.mix_gap
#print axioms GovernanceComparison.mix_tradeoff
#print axioms GovernanceComparison.witness_mix_total
#print axioms GovernanceComparison.mix_total_NEGATIVE
#print axioms GovernanceComparison.mix_pro_rata_composition
#print axioms GovernanceComparison.mix_pro_rata_composition_witness
#print axioms GovernanceComparison.mix_pro_rata_composition_NEGATIVE
