/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StochasticWorkerOwnerGEPartialDepreciation

/-!
# Partial-depreciation stochastic joint (Stage 1699)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `partial_depreciation_stochastic_PARTIAL` composes Stage 1193 `clearing_every_history` (factor exhaustion at every history) with `saving_share_state_contingent` (full-depreciation regression of the state-contingent share). The stochastic tuple is not identified with the 1656 tuple.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage 1193 `ownership_does_not_insure_wage_risk` unchanged.

**Non-vacuity.** Concrete `α = β = δ = 1/2`.

**Status: PARTIAL (COMPOSE). Stochastic partial-depreciation legs joined; identification with 1656 and derivation of supplied coordinates remain open.**

**Strict NEGATIVE.** OPEN, with reason. The stated conclusion
does not use the hypotheses on `θ` or price, and the
exhaustion leg is a coefficient identity in the production
shares `α`, `1 - α - γ`, `γ`. Dropping a named hypothesis at
the concrete tuple does not falsify a headline leg. The
second leg is conditional on `δ = 1` inside the conclusion.
No strict NEGATIVE is claimed for this stage.

-/

namespace PartialDepreciationStochasticJoint

/-- **Headline (COMPOSE, PARTIAL).** Factor exhaustion at every
history/date, and the state-contingent saving share regresses to
`αβ` at full depreciation. -/
theorem partial_depreciation_stochastic_PARTIAL
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {θ p : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hp : 0 < p)
    (hK : ∀ h t, 0 < E.K h t) (hL : ∀ h t, 0 < E.L h t)
    (hC : ∀ h t, 0 < E.C h t) :
    (∀ h t,
        ComputeAugmentedProduction.rentC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.K h t
          + ComputeAugmentedProduction.wageC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.L h t
          + ComputeAugmentedProduction.rC (E.tech.A (h t)) E.α E.γ
            (E.K h t) (E.L h t) (E.C h t) * E.C h t
          = StochasticWorkerOwnerGEPartialDepreciation.outPath E h t) ∧
    ∀ h t, 0 < E.K h t → E.δ = 1 →
      (E.β * StochasticOwnerSaving.wealth E.δ E.α (E.tech.A (h t))
          (E.K h t) - (1 - E.δ) * E.K h t)
        / FactorPrices.output (E.tech.A (h t)) E.α (E.K h t) 1
        = E.α * E.β :=
  ⟨fun h t =>
      (StochasticWorkerOwnerGEPartialDepreciation.clearing_every_history
        E hθ0 hθ1 hp hK hL hC).1 h t |>.2.2.2,
   fun h t hKt hδ =>
     (StochasticWorkerOwnerGEPartialDepreciation.saving_share_state_contingent
       E h t hKt).1.2.2 hδ⟩

theorem ownership_does_not_insure_NEGATIVE
    (β w Hh : ℝ) (hbelow : β * w < (1 - β) * Hh) :
    β * w - (1 - β) * Hh < 0 ∧ 0 < (1 - β) * Hh - β * w := by
  constructor <;> linarith

theorem witness_concrete :
    ∃ α β δ : ℝ, 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ δ < 1 ∧
      α * β = 1 / 4 := by
  refine ⟨1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩


/-- Concrete one-state stochastic tuple for the strict witness:
productivity `2`, unit stocks at every history and date. -/
noncomputable def witnessE :
    StochasticWorkerOwnerGEPartialDepreciation.StochGE (Fin 1)
      (Fin 1) where
  tech :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      A := fun _ => 2
      hA := fun _ => by norm_num
      δw := fun _ => 0
      δr := fun _ => 0
      δo := fun _ => 0
      hδ := fun _ => ⟨by norm_num, by norm_num, by norm_num,
        by norm_num⟩ }
  demand :=
    { P := fun _ _ => 1
      hP := ⟨fun _ _ => by norm_num, fun _ => by simp⟩
      e := fun _ => 1
      he := fun _ => one_pos }
  α := 1 / 4
  γ := 1 / 2
  β := 1 / 2
  δ := 1 / 2
  δc := 0
  K0 := 1
  H :=
    { ℓ := fun _ => 1
      k0 := fun _ => 1
      ℓ_nonneg := fun _ => by norm_num
      k0_nonneg := fun _ => by norm_num
      has := fun _ => Or.inl one_pos
      ℓ_sum := by simp
      k0_sum := by simp }
  K := fun _ _ => 1
  Kc := fun _ _ => 1
  L := fun _ _ => 1
  C := fun _ _ => 1

/-- **Strict witness.** The headline applied at the concrete
one-state tuple above, `θ = 1 / 2`, price `1`, unit stocks.
The exhaustion leg is a coefficient identity in the production
shares. The hypotheses on `θ` and price do not enter the
stated conclusion. -/
theorem headline_witness :
    (∀ h t,
      ComputeAugmentedProduction.rentC (witnessE.tech.A (h t))
            witnessE.α witnessE.γ (witnessE.K h t)
            (witnessE.L h t) (witnessE.C h t) * witnessE.K h t
          + ComputeAugmentedProduction.wageC (witnessE.tech.A (h t))
              witnessE.α witnessE.γ (witnessE.K h t)
              (witnessE.L h t) (witnessE.C h t) * witnessE.L h t
          + ComputeAugmentedProduction.rC (witnessE.tech.A (h t))
              witnessE.α witnessE.γ (witnessE.K h t)
              (witnessE.L h t) (witnessE.C h t) * witnessE.C h t
        = StochasticWorkerOwnerGEPartialDepreciation.outPath
            witnessE h t) ∧
    ∀ h t, 0 < witnessE.K h t → witnessE.δ = 1 →
      (witnessE.β * StochasticOwnerSaving.wealth witnessE.δ
            witnessE.α (witnessE.tech.A (h t)) (witnessE.K h t)
          - (1 - witnessE.δ) * witnessE.K h t)
        / FactorPrices.output (witnessE.tech.A (h t)) witnessE.α
            (witnessE.K h t) 1
        = witnessE.α * witnessE.β :=
  partial_depreciation_stochastic_PARTIAL witnessE (θ := 1 / 2)
    (p := 1) (by norm_num) (by norm_num) one_pos
    (fun _ _ => one_pos) (fun _ _ => one_pos) (fun _ _ => one_pos)

end PartialDepreciationStochasticJoint

#print axioms PartialDepreciationStochasticJoint.partial_depreciation_stochastic_PARTIAL
#print axioms PartialDepreciationStochasticJoint.ownership_does_not_insure_NEGATIVE
#print axioms PartialDepreciationStochasticJoint.witness_concrete

#print axioms PartialDepreciationStochasticJoint.witnessE
#print axioms PartialDepreciationStochasticJoint.headline_witness
