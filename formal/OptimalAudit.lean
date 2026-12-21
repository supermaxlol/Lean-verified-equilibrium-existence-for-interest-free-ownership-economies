/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import EvidenceCost
import ArbiterIncentives

/-!
# Optimal audit under limited resources (Stage 1053)

Claims `i` carry gains `G i ≥ 0` from falsity; the penalty is `F > 0` and a check costs
`c > 0`. Deterring claim `i` needs check probability `G i / F` (Stage 1051).

* `deter_all_iff`: a budget `B` deters every claim at least cost exactly when
  `c ∑ G i / F ≤ B`.
* `budget_short` (NEGATIVE): with a smaller budget, every check plan within it leaves some claim
  checked below its deterring rate.

Built on earlier stages: Stage 1051 and Stage 418's `minAudit_least` (`least_audit_418`).

**Not claimed here.** Which claims to leave undeterred when the budget is short.
-/

namespace OptimalAudit

open Finset BigOperators

variable {ι : Type*}

theorem deter_all_iff (s : Finset ι) (G : ι → ℝ) {F c B : ℝ} :
    ∑ i ∈ s, c * (G i / F) ≤ B ↔ c * (∑ i ∈ s, G i) / F ≤ B := by
  rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]

theorem budget_short (s : Finset ι) (G a : ι → ℝ) {F c B : ℝ} (hc : 0 < c)
    (hplan : ∑ i ∈ s, c * a i ≤ B) (hshort : B < ∑ i ∈ s, c * (G i / F)) :
    ∃ i ∈ s, a i < G i / F := by
  by_contra h
  push Not at h
  have := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) hc.le
  linarith

/-- Stage 418: the least deterring audit is least. -/
alias least_audit_418 := ArbiterIncentives.minAudit_least

/-- Composition (fix-brief alias round): `deter_all_iff` composed with Stage 418's
`minAudit_least` (`least_audit_418`), applied in the proof: a budget covering the least
deterring cost deters every claim, and no audit rate below `minAudit B' S` deters a side
payment of `B'`. -/
theorem deter_all_least_composition (s : Finset ι) (G : ι → ℝ) {F c B B' S q : ℝ}
    (hS : 0 < S)
    (hdet : ∀ f, ArbiterIncentives.wrong f B' q S ≤ ArbiterIncentives.honest f)
    (hbudget : c * (∑ i ∈ s, G i) / F ≤ B) :
    (∑ i ∈ s, c * (G i / F) ≤ B) ∧ ArbiterIncentives.minAudit B' S ≤ q :=
  ⟨(deter_all_iff s G).mpr hbudget, least_audit_418 hS hdet⟩

/-- Witness for `deter_all_least_composition`: one claim with gain `4`, penalty `F = 2`,
check cost `c = 1`, budget `B = 2`; side payment `B' = 10`, stake `S = 100`, audit rate
`q = 1/10` (wrong ruling pays `f + 10 - 10 = f`); hypotheses checked and the composition
applied. -/
theorem deter_all_least_composition_witness :
    (0 : ℝ) < 100 ∧
      (∀ f, ArbiterIncentives.wrong f 10 (1 / 10) 100 ≤ ArbiterIncentives.honest f) ∧
      (1 : ℝ) * (∑ i ∈ ({0} : Finset (Fin 1)), (fun _ => (4 : ℝ)) i) / 2 ≤ 2 ∧
      (∑ i ∈ ({0} : Finset (Fin 1)), (1 : ℝ) * ((fun _ => (4 : ℝ)) i / 2) ≤ 2) ∧
      ArbiterIncentives.minAudit 10 100 ≤ 1 / 10 := by
  have hdet : ∀ f, ArbiterIncentives.wrong f 10 (1 / 10) 100
      ≤ ArbiterIncentives.honest f := by
    intro f
    unfold ArbiterIncentives.wrong ArbiterIncentives.honest
    norm_num
  refine ⟨by norm_num, hdet, by norm_num, ?_⟩
  exact deter_all_least_composition {0} (fun _ => 4) (by norm_num) hdet (by norm_num)

/-- NEGATIVE for `deter_all_least_composition`: dropping the named hypothesis `hdet`
(the audit rate deters) in the same model breaks leastness: at `B' = 10`, `S = 100`,
`q = 0`, `minAudit 10 100 = 1/10 ≤ 0` is false, while `hS` and `hbudget` still hold. -/
theorem deter_all_least_composition_NEGATIVE :
    (0 : ℝ) < 100 ∧
      (1 : ℝ) * (∑ i ∈ ({0} : Finset (Fin 1)), (fun _ => (4 : ℝ)) i) / 2 ≤ 2 ∧
      ¬ ArbiterIncentives.minAudit 10 100 ≤ 0 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  norm_num [ArbiterIncentives.minAudit]

end OptimalAudit

#print axioms OptimalAudit.deter_all_iff
#print axioms OptimalAudit.budget_short
#print axioms OptimalAudit.least_audit_418
#print axioms OptimalAudit.deter_all_least_composition
#print axioms OptimalAudit.deter_all_least_composition_witness
#print axioms OptimalAudit.deter_all_least_composition_NEGATIVE
