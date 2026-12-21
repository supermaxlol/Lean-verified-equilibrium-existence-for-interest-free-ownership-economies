/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shehzad Ahmed
-/
import Mathlib
import StateContingentIssues
import StateContingentCRRA
import ConvexOrderRiskSharing

/-!
# State-contingent ownership claims and risk sharing (Stage 1045)

Households hold ownership claims whose payoff depends on the state. Output in state `s` is
`Y s > 0`. A planner gives household `i` the weight `w i > 0`; households have log utility.

* `share_optimal`: in each state, giving household `i` the fixed fraction `w i / W` of output
  maximises `∑ w i log c i` over every split of that output (`W = ∑ w`).
* `risk_sharing_optimal`: so with common beliefs, constant ownership shares of output maximise the
  weighted expected log utility over every state-by-state allocation. Equity shares alone share
  risk optimally. No debt and no interest-bearing claim is needed.
* `shares_feasible`: these shares exhaust output in every state.

Built on earlier stages: Stage 453's `contingent_optimal` (`contingent_log_453`) and Stage 477's
`crra_optimal` (`contingent_crra_453`): optimal spending on state-contingent issues for log and
CRRA households. Stage 862's `concave_utility_prefers_convex_order_smaller`
(`convex_order_862`): a concave household prefers a less risky payoff with the same mean.

**Not claimed here.** Optimal risk sharing for CRRA utilities that differ across households, or
with different beliefs.
-/

namespace ContingentOwnership

open Finset BigOperators

variable {I S : Type*} [Fintype I] [Fintype S]

/-- Within one state: the fixed-share split maximises weighted log utility. -/
theorem share_optimal {w c : I → ℝ} {Y : ℝ} (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < c i)
    (hY : ∑ i, c i = Y) (hY0 : 0 < Y) :
    ∑ i, w i * Real.log (c i) ≤ ∑ i, w i * Real.log (w i / (∑ j, w j) * Y) := by
  set L := ∑ j, w j with hL
  have hL0 : 0 < L := by
    obtain ⟨i⟩ := (show Nonempty I from by
      by_contra hn
      rw [not_nonempty_iff] at hn
      simp at hY; linarith)
    exact Finset.sum_pos (fun j _ => hw j) ⟨i, Finset.mem_univ _⟩
  have hcs : ∀ i, 0 < w i / L * Y := fun i => mul_pos (div_pos (hw i) hL0) hY0
  have key : ∀ i, w i * Real.log (c i) - w i * Real.log (w i / L * Y) ≤
      L / Y * c i - w i := by
    intro i
    have h := Real.log_le_sub_one_of_pos (div_pos (hc i) (hcs i))
    rw [Real.log_div (hc i).ne' (hcs i).ne'] at h
    have e : w i * (c i / (w i / L * Y) - 1) = L / Y * c i - w i := by
      field_simp [(hw i).ne']
    nlinarith [mul_le_mul_of_nonneg_left h (hw i).le]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hY, ← hL] at hsum
  have : L / Y * Y - L = 0 := by field_simp; ring
  linarith

theorem shares_feasible {w : I → ℝ} (hL : 0 < ∑ j, w j) (Y : ℝ) :
    ∑ i, w i / (∑ j, w j) * Y = Y := by
  rw [← Finset.sum_mul, ← Finset.sum_div]; field_simp

/-- Across states, with common beliefs `π`: constant shares maximise weighted expected log
utility over every allocation that exhausts output in each state. -/
theorem risk_sharing_optimal {w : I → ℝ} {π Y : S → ℝ} {c : S → I → ℝ} (hw : ∀ i, 0 < w i)
    (hπ : ∀ s, 0 ≤ π s) (hY0 : ∀ s, 0 < Y s) (hc : ∀ s i, 0 < c s i)
    (hY : ∀ s, ∑ i, c s i = Y s) :
    ∑ s, π s * ∑ i, w i * Real.log (c s i) ≤
      ∑ s, π s * ∑ i, w i * Real.log (w i / (∑ j, w j) * Y s) :=
  Finset.sum_le_sum fun s _ =>
    mul_le_mul_of_nonneg_left (share_optimal hw (hc s) (hY s) (hY0 s)) (hπ s)

/-- Stage 453: log households spend on each outcome in proportion to its probability. -/
alias contingent_log_453 := StateContingentIssues.contingent_optimal
/-- Stage 477: the CRRA version. -/
alias contingent_crra_453 := StateContingentCRRA.crra_optimal
/-- Stage 862: concave utility prefers the payoff smaller in convex order. -/
alias convex_order_862 := ConvexOrderRiskSharing.concave_utility_prefers_convex_order_smaller

/-- Composition (fix-brief alias round, PARTIAL integration): `shares_feasible` composed
with Stage 453's `contingent_optimal` (`contingent_log_453`), applied in the proof, not
merely cited. `contingent_crra_453` and `convex_order_862` remain aliases not used in
proofs. -/
theorem shares_contingent_composition {J : Type*} [Fintype J] {w : I → ℝ}
    (hL : 0 < ∑ j, w j) (Y : ℝ) (π x q y : J → ℝ) {T : ℝ}
    (hπ0 : ∀ j, 0 < π j) (hπ : ∑ j, π j = 1) (hx : ∀ j, 0 < x j) (hq : ∀ j, 0 < q j)
    (hT : 0 < T) (hy : ∀ j, 0 < y j) (hyT : ∑ j, y j = T) :
    (∑ i, w i / (∑ j, w j) * Y = Y) ∧
      StateContingentIssues.EU π x q y ≤
        StateContingentIssues.EU π x q (fun j => π j * T) :=
  ⟨shares_feasible hL Y, contingent_log_453 π x q y hπ0 hπ hx hq hT hy hyT⟩

/-- Witness for `shares_contingent_composition` with one household and one outcome,
all weights, beliefs and payoffs `1`, `Y = 2`, `T = 1`; hypotheses checked and the
composition applied. -/
theorem shares_contingent_composition_witness :
    (0 : ℝ) < ∑ j : Fin 1, (fun _ => (1 : ℝ)) j ∧
      (∑ j : Fin 1, (fun _ => (1 : ℝ)) j = 1) ∧
      (∑ i : Fin 1, (fun _ => (1 : ℝ)) i / (∑ j : Fin 1, (fun _ => (1 : ℝ)) j) * 2 = 2) ∧
      StateContingentIssues.EU (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) ≤
        StateContingentIssues.EU (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => 1)
          (fun _ : Fin 1 => 1) (fun j : Fin 1 => (fun _ : Fin 1 => (1 : ℝ)) j * 1) := by
  refine ⟨by norm_num [Fin.sum_univ_one], by norm_num [Fin.sum_univ_one], ?_⟩
  exact shares_contingent_composition (I := Fin 1) (J := Fin 1) (w := fun _ : Fin 1 => (1 : ℝ))
    (T := 1) (by norm_num [Fin.sum_univ_one]) 2 (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
    (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1) (fun _ => by norm_num) (by simp)
    (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_one])

/-- NEGATIVE for `shares_contingent_composition`: dropping the named hypothesis `hL`
(positive total weight) in the same model breaks `shares_feasible`: with `w = 0` the
shares pay `0`, not `Y = 2`. -/
theorem shares_contingent_composition_NEGATIVE :
    ¬ ∀ (w : Fin 1 → ℝ) (Y : ℝ) (π x q y : Fin 1 → ℝ) (T : ℝ),
      (∀ j, 0 < π j) → ∑ j, π j = 1 → (∀ j, 0 < x j) → (∀ j, 0 < q j) → 0 < T →
      (∀ j, 0 < y j) → ∑ j, y j = T →
      (∑ i, w i / (∑ j, w j) * Y = Y) ∧
        StateContingentIssues.EU π x q y ≤
          StateContingentIssues.EU π x q (fun j => π j * T) := by
  intro h
  have h1 := (h (fun _ => 0) 2 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) 1
    (fun _ => by norm_num) (by norm_num [Fin.sum_univ_one]) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num) (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_one])).1
  norm_num [Fin.sum_univ_one] at h1

/-- NEGATIVE (backfill) for `shares_contingent_composition`, replacing the
division-by-zero mechanism above (at `w = 0` the share term is `0 / 0`), which is
left unchanged but not counted: dropping the single named hypothesis `hyT`
(`∑ j, y j = T`) in the same one-household/one-outcome model, with
`π = x = q = 1`, `T = 1` and `y = 2` (all other hypotheses holding), expected
utility is `log 2 > 0`, above the claimed optimum `0`, so the optimality bound
in the composition fails. -/
theorem shares_contingent_composition_NEGATIVE_dropping_hyT :
    (∑ j : Fin 1, (fun _ : Fin 1 => (2 : ℝ)) j) ≠ 1 ∧
      ¬ StateContingentIssues.EU (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) ≤
        StateContingentIssues.EU (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (fun _ : Fin 1 => (1 : ℝ)) (fun j : Fin 1 => (fun _ : Fin 1 => (1 : ℝ)) j * 1) := by
  refine ⟨by norm_num [Fin.sum_univ_one], ?_⟩
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hEU : StateContingentIssues.EU (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (2 : ℝ)) = Real.log 2 := by
    simp [StateContingentIssues.EU]
  have hEU2 : StateContingentIssues.EU (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
        (fun _ : Fin 1 => (1 : ℝ)) (fun j : Fin 1 => (fun _ : Fin 1 => (1 : ℝ)) j * 1) = 0 := by
    simp [StateContingentIssues.EU]
  rw [hEU, hEU2]
  exact not_le_of_gt hlog

end ContingentOwnership

#print axioms ContingentOwnership.share_optimal
#print axioms ContingentOwnership.shares_feasible
#print axioms ContingentOwnership.risk_sharing_optimal
#print axioms ContingentOwnership.contingent_log_453
#print axioms ContingentOwnership.contingent_crra_453
#print axioms ContingentOwnership.convex_order_862
#print axioms ContingentOwnership.shares_contingent_composition
#print axioms ContingentOwnership.shares_contingent_composition_witness
#print axioms ContingentOwnership.shares_contingent_composition_NEGATIVE
#print axioms ContingentOwnership.shares_contingent_composition_NEGATIVE_dropping_hyT
