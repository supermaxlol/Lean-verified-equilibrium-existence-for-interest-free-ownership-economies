/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import StochasticWorkerOwnerGEPartialDepreciation
import WholeDomainSuccessorClosure

/-!
# Deterministic tuple as degenerate stochastic (Stage 1697)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `deterministic_as_degenerate_stochastic_PARTIAL` is Stage 1193 `degenerate_and_independent_regression` read as the deterministic regression: constant technology and history-independent stocks make output the deterministic production function at every history/date, and independent shocks have zero covariance. No identification with the Stage 1321/1656 deterministic tuple is proved.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage 1193 `ownership_does_not_insure_wage_risk`, transported unchanged: ownership does not insure wage risk, so degeneracy cannot be read as insurance.

**Non-vacuity.** Stage 1324 `kernel_nonempty_witness`: the deterministic kernel hypothesis is inhabited at unit stocks.

**Status: PARTIAL (BRIDGE). Degenerate regression proved; deterministic-tuple identification not discharged.**

**Hollow leg.** The output leg of the headline is hollow:
`outPath` is defined as the production function at realised
productivity and stocks, so the leg substitutes the constant
hypotheses into that definition. The covariance leg is the
substantive leg. `headline_witness` applies the headline at a
concrete one-state tuple. `technology_drop_NEGATIVE` drops
the constant-technology hypothesis at a wrong constant.

-/

namespace DeterministicTupleDegenerateStochastic

/-- **Headline (BRIDGE, PARTIAL).** Degenerate stochastic regression:
output is history-independent deterministic production and independent
shock components are uncorrelated. -/
theorem deterministic_as_degenerate_stochastic_PARTIAL
    {S ι : Type*} [Fintype S] [Fintype ι]
    (E : StochasticWorkerOwnerGEPartialDepreciation.StochGE S ι)
    {A₀ : ℝ} {K₀ L₀ C₀ : ℕ → ℝ}
    (hA : ∀ s, E.tech.A s = A₀)
    (hK : ∀ h t, E.K h t = K₀ t) (hL : ∀ h t, E.L h t = L₀ t)
    (hC : ∀ h t, E.C h t = C₀ t)
    {μ : S × S → ℝ} {μS μT : S → ℝ}
    (hμ : CorrelatedComputeShockLaw.Independent μ μS μT)
    (hμS : MarkovStationary.Law μS) (hμT : MarkovStationary.Law μT)
    (f g : S → ℝ) :
    (∀ h t, StochasticWorkerOwnerGEPartialDepreciation.outPath E h t
      = ComputeAugmentedProduction.Y A₀ E.α E.γ (K₀ t) (L₀ t) (C₀ t)) ∧
    CorrelatedComputeShockLaw.cov μ (fun x => f x.1) (fun x => g x.2)
      = 0 := by
  obtain ⟨hout, hcov, -⟩ :=
    StochasticWorkerOwnerGEPartialDepreciation.degenerate_and_independent_regression
      E hA hK hL hC hμ hμS hμT f g
  exact ⟨hout, hcov⟩

theorem ownership_does_not_insure_NEGATIVE
    (β w Hh : ℝ) (hbelow : β * w < (1 - β) * Hh) :
    β * w - (1 - β) * Hh < 0 ∧ 0 < (1 - β) * Hh - β * w := by
  constructor <;> linarith

theorem witness_concrete :
    ∃ (par : DynamicComputeEquilibriumState.ComputeEquilibriumParams
          (Fin 1) (Fin 1) (Fin 1))
        (menu : GovernanceFeedbackAndAmendment.GovernanceMenu (Fin 1))
        (b : InvariantDomainAndTruncation.DomainBounds)
        (s0 : ESCBookBudgetDynamics.EndogenousState (Fin 1) Unit
          (Fin 1)),
      s0 ∈ WholeDomainSuccessorClosure.SuccessorViabilityKernel
          (P := Unit) par menu b ∧
        s0 ∈ InvariantDomainAndTruncation.InvariantStates
          (P := Unit) par menu b ∧ s0.K = 1 ∧ s0.Kc = 1 :=
  WholeDomainSuccessorClosure.kernel_nonempty_witness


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
one-state tuple above, constant technology `2`, unit stock
paths, independent unit law, and unit functions. The output leg
is hollow in the headline: `outPath` is defined as the
production function at the realised productivity and stocks,
so that leg is substitution of the constant hypotheses into
the definition. The covariance leg is the substantive leg. -/
theorem headline_witness :
    (∀ h t,
      StochasticWorkerOwnerGEPartialDepreciation.outPath witnessE
          h t
        = ComputeAugmentedProduction.Y 2 witnessE.α witnessE.γ
            ((fun _ : ℕ => (1 : ℝ)) t)
            ((fun _ : ℕ => (1 : ℝ)) t)
            ((fun _ : ℕ => (1 : ℝ)) t)) ∧
    CorrelatedComputeShockLaw.cov (fun _ : Fin 1 × Fin 1 => (1 : ℝ))
        (fun x => (fun _ : Fin 1 => (1 : ℝ)) x.1)
        (fun x => (fun _ : Fin 1 => (1 : ℝ)) x.2) = 0 :=
  deterministic_as_degenerate_stochastic_PARTIAL witnessE
    (A₀ := 2) (K₀ := fun _ : ℕ => (1 : ℝ))
    (L₀ := fun _ : ℕ => (1 : ℝ)) (C₀ := fun _ : ℕ => (1 : ℝ))
    (μ := fun _ : Fin 1 × Fin 1 => (1 : ℝ))
    (μS := fun _ : Fin 1 => (1 : ℝ))
    (μT := fun _ : Fin 1 => (1 : ℝ))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun _ => by norm_num)
    ⟨fun _ => by norm_num, by simp⟩
    ⟨fun _ => by norm_num, by simp⟩
    (fun _ => 1) (fun _ => 1)

/-- **Strict NEGATIVE: `hA` dropped.** Same concrete tuple, but
with constant technology restamped to `1` in place of the
actual `2`: output at unit stocks is `2`, not `1`, so the
output leg fails. -/
theorem technology_drop_NEGATIVE :
    ¬ StochasticWorkerOwnerGEPartialDepreciation.outPath witnessE
        (fun _ => 0) 0
      = ComputeAugmentedProduction.Y 1 witnessE.α witnessE.γ 1 1 1 := by
  norm_num [StochasticWorkerOwnerGEPartialDepreciation.outPath,
    ComputeAugmentedProduction.Y, witnessE]

end DeterministicTupleDegenerateStochastic

#print axioms DeterministicTupleDegenerateStochastic.deterministic_as_degenerate_stochastic_PARTIAL
#print axioms DeterministicTupleDegenerateStochastic.ownership_does_not_insure_NEGATIVE
#print axioms DeterministicTupleDegenerateStochastic.witness_concrete

#print axioms DeterministicTupleDegenerateStochastic.witnessE
#print axioms DeterministicTupleDegenerateStochastic.headline_witness
#print axioms DeterministicTupleDegenerateStochastic.technology_drop_NEGATIVE
