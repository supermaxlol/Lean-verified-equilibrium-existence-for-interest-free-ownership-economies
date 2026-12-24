/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import GovernanceComparison
import SupplyChainRisk
import EnergyFundEquilibrium
import ObsolescenceGap

/-!
# Comparing economic constitutions (Stage 1094)

**Status: PROVED.**

A constitution here is a choice of rules: how payouts are shared, and whether enterprises are
financed by ownership or by debt.

* `no_dominance`: between two mixed payout rules with `μ1 < μ2` and `T > 0`, the second gives a
  higher floor and the first a higher reward for holding more. Neither rule beats the other on
  both.
* `ownership_vs_debt`: along a supply chain, ownership payments never exceed revenue earned and
  reach every enterprise when shares and first revenue are positive, while a debt shortfall is
  passed on to the next creditor.

**Built on earlier stages.** Stage 1088 (`mix_floor`, `mix_gap`), Stage 1076 (`own_total_le`,
`own_reaches`, `debt_cut_off`). The energy fund under ownership is set against a debt-financed
project that is exhausted (Stage 817, `debt_contrast_817`); owner-financed capacity never opens a
value gap while debt can (Stage 811, `no_gap_811`, `gap_opens_811`).

**Not claimed here.** A complete ranking of constitutions; this stage shows trade-offs and
dominance where they hold.
-/

noncomputable section
open scoped BigOperators

namespace ConstitutionComparison

theorem no_dominance {μ1 μ2 T : ℝ} (hμ : μ1 < μ2) (hT : 0 < T) {N : ℝ} (hN : 0 < N) :
    μ1 * T / N < μ2 * T / N ∧ (1 - μ2) * T < (1 - μ1) * T :=
  ⟨div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hμ hT) hN, by nlinarith⟩

theorem ownership_vs_debt {Y a P : ℕ → ℝ} (hY : ∀ k, 0 ≤ Y k) (ha : ∀ k, 0 < a k)
    (ha1 : ∀ k, a k ≤ 1) (hY0 : 0 < Y 0) {k : ℕ} (hk : Y k + DebtCascade.pD Y P k < P k) :
    (∀ n, DebtCascade.pO Y a n ≤ ∑ j ∈ Finset.range n, Y j) ∧
    (∀ n, 0 < DebtCascade.pO Y a (n + 1)) ∧ DebtCascade.pD Y P (k + 1) < P k :=
  ⟨SupplyChainRisk.own_total_le hY (fun j => (ha j).le) ha1, SupplyChainRisk.own_reaches hY ha hY0,
    SupplyChainRisk.debt_cut_off hk⟩

alias debt_contrast_817 := EnergyFundEquilibrium.debt_contrast
alias no_gap_811 := ObsolescenceGap.own_no_gap
alias gap_opens_811 := ObsolescenceGap.gap_opens

/-- Witness (Stage 1094): `ownership_vs_debt` applied by name on the chain where
every enterprise earns `1`, passes on ownership share `1 / 2`, and owes debt
payment `5`, with the shortfall at link `0`; every hypothesis is checked. -/
theorem witness_ownership_vs_debt :
    (∀ k : ℕ, 0 ≤ (fun _ : ℕ => (1 : ℝ)) k) ∧
    (∀ k : ℕ, 0 < (fun _ : ℕ => (1 / 2 : ℝ)) k) ∧
    (∀ k : ℕ, (fun _ : ℕ => (1 / 2 : ℝ)) k ≤ 1) ∧
    0 < (fun _ : ℕ => (1 : ℝ)) 0 ∧
    (fun _ : ℕ => (1 : ℝ)) 0 +
      DebtCascade.pD (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (5 : ℝ)) 0 <
      (fun _ : ℕ => (5 : ℝ)) 0 ∧
    ((∀ n, DebtCascade.pO (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 / 2 : ℝ)) n ≤
        ∑ j ∈ Finset.range n, (fun _ : ℕ => (1 : ℝ)) j) ∧
      (∀ n, 0 < DebtCascade.pO (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (1 / 2 : ℝ))
        (n + 1)) ∧
      DebtCascade.pD (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (5 : ℝ)) (0 + 1) <
        (fun _ : ℕ => (5 : ℝ)) 0) := by
  have hY : ∀ k : ℕ, 0 ≤ (fun _ : ℕ => (1 : ℝ)) k := fun _ => by norm_num
  have ha : ∀ k : ℕ, 0 < (fun _ : ℕ => (1 / 2 : ℝ)) k := fun _ => by norm_num
  have ha1 : ∀ k : ℕ, (fun _ : ℕ => (1 / 2 : ℝ)) k ≤ 1 := fun _ => by norm_num
  have hY0 : 0 < (fun _ : ℕ => (1 : ℝ)) 0 := by norm_num
  have hk : (fun _ : ℕ => (1 : ℝ)) 0 +
      DebtCascade.pD (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (5 : ℝ)) 0 <
      (fun _ : ℕ => (5 : ℝ)) 0 := by norm_num [DebtCascade.pD]
  exact ⟨hY, ha, ha1, hY0, hk, ownership_vs_debt hY ha ha1 hY0 hk⟩

/-- NEGATIVE (Stage 1094): dropping the single named hypothesis `ha` (every
ownership share is positive) in the same chain breaks `ownership_vs_debt`: with
the same revenue `1` and debt payment `5` but share `0`, the first downstream
ownership payment is `0`, so ownership no longer reaches every enterprise. -/
theorem ownership_vs_debt_NEGATIVE :
    (∀ k : ℕ, 0 ≤ (fun _ : ℕ => (1 : ℝ)) k) ∧
    ¬ (∀ k : ℕ, 0 < (fun _ : ℕ => (0 : ℝ)) k) ∧
    (∀ k : ℕ, (fun _ : ℕ => (0 : ℝ)) k ≤ 1) ∧
    0 < (fun _ : ℕ => (1 : ℝ)) 0 ∧
    (fun _ : ℕ => (1 : ℝ)) 0 +
      DebtCascade.pD (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (5 : ℝ)) 0 <
      (fun _ : ℕ => (5 : ℝ)) 0 ∧
    ¬ ((∀ n, DebtCascade.pO (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ)) n ≤
        ∑ j ∈ Finset.range n, (fun _ : ℕ => (1 : ℝ)) j) ∧
      (∀ n, 0 < DebtCascade.pO (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (0 : ℝ))
        (n + 1)) ∧
      DebtCascade.pD (fun _ : ℕ => (1 : ℝ)) (fun _ : ℕ => (5 : ℝ)) (0 + 1) <
        (fun _ : ℕ => (5 : ℝ)) 0) := by
  refine ⟨fun _ => by norm_num, fun ha => lt_irrefl 0 (ha 0),
    fun _ => by norm_num, by norm_num, by norm_num [DebtCascade.pD], ?_⟩
  intro h
  have h1 := h.2.1 0
  simp [DebtCascade.pO] at h1

end ConstitutionComparison

#print axioms ConstitutionComparison.no_dominance
#print axioms ConstitutionComparison.ownership_vs_debt
#print axioms ConstitutionComparison.witness_ownership_vs_debt
#print axioms ConstitutionComparison.ownership_vs_debt_NEGATIVE
