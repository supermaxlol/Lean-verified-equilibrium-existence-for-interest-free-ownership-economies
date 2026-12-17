/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AutomationOwnership
import OwnershipDistribution
import OwnershipShareMap

/-!
# Post-wage restated in derived coordinates (Stage 1724)

Integrated in v2.34. Base is v2.33 through Stage 1666
plus the 1667--1716 closure drafts (not imported). This file
composes named published base theorems in-proof; it redefines no
income, wealth or share object and imports no neighbouring stage.

**Headline.** `post_wage_derived_coordinates_PARTIAL` restates
Stage 1662 `post_wage_regime_restriction` with the ownership
distribution substituted by the derived successor shares
`θ = OwnershipShareMap.shareSuccessor par con γi x` and the
ownership floor substituted by the derived equal-part floor
`(1 - lamUsed con x) * γi / card I / (1 + γi)` (Stage 1257
`successor_simplex_floor`): at labour share `0`, income is the
derived share of revenue, total income is revenue, the derived
floor is an income floor, and at zero labour income wealth and
consumption demand are the derived share of profit and of
aggregate demand. Simplex and floor for `θ` are derived, not
supplied hypotheses; the substitution is definitional in the
statement and no second tuple is conjoined.

**Kill criterion applied.** Revenue `R`, profit `π`, prices,
wage shares, and the restriction `lam = 0` itself remain
supplied: deriving automation (`lam = 0`) from firm choice,
revenue/prices at a joint fixed point, or transfers replacing
wages would need new supplied fields. Per the kill criterion
the stage stops at PARTIAL and does not conjoin the Stage 1656
tuple or a post-wage existence leg.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| `par`, validity, constitution bounds, issuance `γi`, current shares `x` on the simplex | Supplied |
| Wage shares `wsh` summing to `1`, revenue `R ≥ 0`, profit `π`, weights `α`, prices `p`, labour incomes `L h = 0` | Supplied; `lam = 0` imposed, not derived |
| Ownership distribution `θ = shareSuccessor par con γi x`, on the simplex | Derived (Stage 1257) |
| Ownership floor `(1 - lamUsed con x) * γi / card I / (1 + γi) ≤ θ i` | Derived (`successor_simplex_floor`) |
| Income `= θ h * R`, total `= R`, derived-floor income bound, wealth `= θ h * π`, demand share | Derived in-proof (Stages 251/250, the Stage 1662 legs, at derived `θ`) |
| Derivation of `lam = 0`, `R`, `π`, prices; joint fixed point; transfers | Not claimed; PARTIAL residual |

**NEGATIVE.** Assetless post-wage household receives zero income
at any positive revenue (Stage 251 `assetless_income`,
Stage 1662 NEGATIVE): derived coordinates
create no claim without an ownership share.

**Non-vacuity.** Successor shares `(3/8, 5/8)` (Stage 1257
witness, via Stage 1668 values recomputed from base) at revenue
`8` give post-wage incomes `3` and `5`, totalling `8`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline on the stationary witness parameters with constitution floor `0`, issuance `1/4`, unit shares and wage shares, zero labour incomes, revenue and profit `8`. `labour_income_drop_NEGATIVE` sets labour income `1`, dropping `L h = 0`; the wealth leg fails. Hollow legs named: income and wealth equalities unfold their definitions at zero labour share and zero labour income.

**Status: PARTIAL (BRIDGE restatement). Post-wage restriction
at derived ownership shares and derived floor; automation,
revenue and prices still supplied, by the kill criterion.**
-/

namespace PostWageDerivedCoordinates

/-- **Headline (BRIDGE, PARTIAL).** Stage 1662 post-wage
restriction at derived successor ownership shares with the
derived equal-part floor as income floor. -/
theorem post_wage_derived_coordinates_PARTIAL
    {I κ J S : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype κ] [Fintype J] [DecidableEq J] [Fintype S]
    (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
      I κ J)
    (V : DynamicComputeEquilibriumState.ParamsValid par)
    (con : ComputeConstitutionalAmendments.Constitution)
    (hlo0 : 0 ≤ con.lo) (hlo1 : con.lo ≤ 1)
    (γi : ℝ) (hγi : 0 ≤ γi) (x wsh L : I → ℝ)
    (hx : VotedOwnership.Simplex x)
    (R π : ℝ) (α p : S → ℝ)
    (hwsum : ∑ h, wsh h = 1) (hR : 0 ≤ R)
    (hw0 : ∀ h, 0 ≤ wsh h) (hL : ∀ h, L h = 0) :
    (∀ h, AutomationOwnership.income wsh
        (OwnershipShareMap.shareSuccessor par con γi x) R 0 h
      = OwnershipShareMap.shareSuccessor par con γi x h * R) ∧
    (∑ h, AutomationOwnership.income wsh
        (OwnershipShareMap.shareSuccessor par con γi x) R 0 h
      = R) ∧
    (∀ h, ((1 - GovernanceFeedbackAndAmendment.lamUsed con x)
          * γi / (Fintype.card I : ℝ) / (1 + γi)) * R
        ≤ AutomationOwnership.income wsh
            (OwnershipShareMap.shareSuccessor par con γi x)
            R 0 h) ∧
    (∀ h, OwnershipDistribution.wealth L
        (OwnershipShareMap.shareSuccessor par con γi x) π h
      = OwnershipShareMap.shareSuccessor par con γi x h * π) ∧
    (∀ h s, OwnershipDistribution.cdDemand α p
        (OwnershipDistribution.wealth L
          (OwnershipShareMap.shareSuccessor par con γi x) π h) s
      = OwnershipShareMap.shareSuccessor par con γi x h
        * OwnershipDistribution.cdDemand α p π s) := by
  obtain ⟨hsimplex, hfloor, -, -⟩ :=
    OwnershipShareMap.successor_simplex_floor par V con hlo0 hlo1
      γi hγi x hx
  set θ := OwnershipShareMap.shareSuccessor par con γi x with hθ
  set m := (1 - GovernanceFeedbackAndAmendment.lamUsed con x) * γi
    / (Fintype.card I : ℝ) / (1 + γi) with hm
  refine ⟨by intro h; simp [AutomationOwnership.income],
    AutomationOwnership.income_total wsh θ R 0 hwsum hsimplex.2,
    by
      intro h
      have h1 := AutomationOwnership.income_floor wsh θ R 0 m h
        le_rfl zero_le_one (hw0 h) hR (hfloor h)
      simpa using h1,
    by intro h; simp [OwnershipDistribution.wealth, hL h],
    by
      intro h s
      have hwealth : OwnershipDistribution.wealth L θ π h
          = θ h * π := by
        simp [OwnershipDistribution.wealth, hL h]
      rw [hwealth]
      exact OwnershipDistribution.pure_capital_consumption
        α p (θ h) π s⟩

/-- **NEGATIVE.** An assetless household receives zero post-wage
income at any positive revenue (Stage 251 `assetless_income` at `lam = 0`). -/
theorem assetless_post_wage_zero_income_NEGATIVE
    {H : Type*} [Fintype H]
    (wsh θ : H → ℝ) (R : ℝ) (h : H) (hR : 0 < R) (h0 : θ h = 0) :
    AutomationOwnership.income wsh θ R 0 h = 0 ∧
    AutomationOwnership.income wsh θ R 0 h < R := by
  have heq : AutomationOwnership.income wsh θ R 0 h = 0 := by
    rw [AutomationOwnership.assetless_income wsh θ R 0 h h0]
    ring
  exact ⟨heq, by rw [heq]; exact hR⟩

/-- **Non-vacuity witness.** Shares `(3/8, 5/8)` at revenue `8`:
post-wage incomes `3` and `5`, totalling `8`. -/
theorem witness_concrete :
    AutomationOwnership.income ![1 / 2, 1 / 2] ![3 / 8, 5 / 8]
        8 0 0 = 3 ∧
    AutomationOwnership.income ![1 / 2, 1 / 2] ![3 / 8, 5 / 8]
        8 0 1 = 5 ∧
    ∑ h, AutomationOwnership.income ![1 / 2, 1 / 2]
        ![3 / 8, 5 / 8] 8 0 h = 8 := by
  refine ⟨by norm_num [AutomationOwnership.income],
    by norm_num [AutomationOwnership.income], ?_⟩
  norm_num [AutomationOwnership.income, Fin.sum_univ_two]

/-- **Strict witness.** The headline on the stationary witness
parameters, constitution floor `0`, issuance `1/4`, unit shares
and wage shares, zero labour incomes, revenue and profit `8`,
unit demand weights and prices. -/
theorem headline_witness :
    ∃ par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1),
      (∀ h, AutomationOwnership.income (fun _ : Fin 1 => (1 : ℝ))
          (OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ))) 8 0 h
        = OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ)) h * 8) ∧
      (∑ h, AutomationOwnership.income (fun _ : Fin 1 => (1 : ℝ))
          (OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ))) 8 0 h = 8) ∧
      (∀ h, ((1 - GovernanceFeedbackAndAmendment.lamUsed
              (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
                ComputeConstitutionalAmendments.Constitution)
              (fun _ : Fin 1 => (1 : ℝ)))
            * (1 / 4) / (Fintype.card (Fin 1) : ℝ)
            / (1 + 1 / 4)) * 8
          ≤ AutomationOwnership.income (fun _ : Fin 1 => (1 : ℝ))
              (OwnershipShareMap.shareSuccessor par
                (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
                  ComputeConstitutionalAmendments.Constitution)
                (1 / 4) (fun _ : Fin 1 => (1 : ℝ))) 8 0 h) ∧
      (∀ h, OwnershipDistribution.wealth (fun _ : Fin 1 => (0 : ℝ))
          (OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ))) 8 h
        = OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ)) h * 8) ∧
      (∀ h s, OwnershipDistribution.cdDemand
          (fun _ : Fin 1 => (1 : ℝ)) (fun _ : Fin 1 => (1 : ℝ))
          (OwnershipDistribution.wealth (fun _ : Fin 1 => (0 : ℝ))
            (OwnershipShareMap.shareSuccessor par
              (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
                ComputeConstitutionalAmendments.Constitution)
              (1 / 4) (fun _ : Fin 1 => (1 : ℝ))) 8 h) s
        = OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ)) h
          * OwnershipDistribution.cdDemand
              (fun _ : Fin 1 => (1 : ℝ))
              (fun _ : Fin 1 => (1 : ℝ)) 8 s) := by
  obtain ⟨par, V, menu, b, s0, sel, -, -, -, -, -, -, -, -, -⟩ :=
    EndogenousDateConsistency.consistency_witness
  refine ⟨par, ?_⟩
  exact post_wage_derived_coordinates_PARTIAL par V
    ⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ (by norm_num) (by norm_num)
    (1 / 4) (by norm_num) (fun _ => 1) (fun _ => 1) (fun _ => 0)
    ⟨fun _ => by norm_num, by simp⟩ 8 8 (fun _ => 1) (fun _ => 1)
    (by simp) (by norm_num) (fun _ => by norm_num)
    (fun _ => rfl)

/-- **Strict NEGATIVE.** Zero labour income hypothesis dropped
at labour income `1` in the same model: wealth exceeds the
ownership share of profit by exactly that income, so the
wealth leg is false. -/
theorem labour_income_drop_NEGATIVE :
    ∃ par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
        (Fin 1) (Fin 1) (Fin 1),
      (fun _ : Fin 1 => (1 : ℝ)) 0 ≠ 0 ∧
      ¬ (∀ h, OwnershipDistribution.wealth
          (fun _ : Fin 1 => (1 : ℝ))
          (OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ))) 8 h
        = OwnershipShareMap.shareSuccessor par
            (⟨0, 1 / 2, 2 / 3, 1, 0, 0, 0, 0⟩ :
              ComputeConstitutionalAmendments.Constitution)
            (1 / 4) (fun _ : Fin 1 => (1 : ℝ)) h * 8) := by
  obtain ⟨par, V, menu, b, s0, sel, -, -, -, -, -, -, -, -, -⟩ :=
    EndogenousDateConsistency.consistency_witness
  refine ⟨par, by norm_num, fun hwealth => ?_⟩
  have h0 := hwealth 0
  simp [OwnershipDistribution.wealth] at h0


end PostWageDerivedCoordinates

#print axioms
  PostWageDerivedCoordinates.post_wage_derived_coordinates_PARTIAL
#print axioms
  PostWageDerivedCoordinates.assetless_post_wage_zero_income_NEGATIVE
#print axioms PostWageDerivedCoordinates.witness_concrete
#print axioms PostWageDerivedCoordinates.headline_witness
#print axioms PostWageDerivedCoordinates.labour_income_drop_NEGATIVE
