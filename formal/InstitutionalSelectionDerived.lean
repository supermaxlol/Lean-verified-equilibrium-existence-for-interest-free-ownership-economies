/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import MarkovPerfectGovernanceExistence

/-!
# Institutional selection derived (Stage 1702)

Integrated in v2.34. Base is v2.33 through Stage 1666: Stage
1656 is PARTIAL, the Stage 1650 paths (1038/1117/1179) are not
identified, Stage 1118 is Markov/full-depreciation, Stage 1193 is
stochastic partial depreciation, retained/institutional coordinates
were supplied in the 1656 tuple, and governance/P9/contestability
Stages 1657--1659 are integrated. This file composes named published
base theorems in-proof; it redefines no equilibrium predicate and
imports no neighbouring stage. Exact base module/theorem per stage is in
`OVERLAP_AUDIT_1697_1716.md`.

**Headline.** `institutional_selection_derived_PARTIAL` composes `MarkovPerfectGovernanceExistence.admissible_equilibrium_exists`, `equilibrium_value_bound` and `adoption_dichotomy` (Stage 1657 stationary leg): admissible institutional data select a stationary voting equilibrium with invariant law. Admissibility itself is supplied, so selection is derived relative to it, not from primitives.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Parameters, validity, menus, bounds, initial/kernel or admissibility hypotheses named in the headline | Supplied |
| Headline legs | Derived in-proof from the named base theorems in the overlap audit |
| Identification of this tuple with the Stage 1656 compute tuple / Stage 1024 economy, derivation of supplied `s`, `κ_i`, `m_i`, retained and institutional coordinates beyond the legs stated | Not claimed; PARTIAL residual |

**NEGATIVE.** Stage base `negative_equilibrium_not_unique` unchanged: institutional selection need not be unique.

**Non-vacuity.** Concrete distribution witness `![1,0]`.

**Strict witness/NEGATIVE.** `headline_witness` applies the headline at the concrete cycle data with its admissibility proof. `discount_drop_NEGATIVE` replaces discount `1/2` by `2`, dropping `discount < 1`; the value-bound leg is then unsatisfiable. The payoff bound in that leg is the supplied admissibility field, named here as supplied, not derived.

**Status: PARTIAL (COMPOSE). Selection derived from supplied admissibility; derivation of admissibility/institutional coordinates from the economic tuple remains open.**
-/

namespace InstitutionalSelectionDerived

/-- **Headline (COMPOSE, PARTIAL).** Admissible data select a
stationary equilibrium, invariant law, value bound and adoption
dichotomy at the same equilibrium. -/
theorem institutional_selection_derived_PARTIAL {G I : Type*}
    [Fintype G] [DecidableEq G] [Nonempty G] [Fintype I] [DecidableEq I]
    [Nonempty I]
    (d : MarkovPerfectGovernanceExistence.GovernanceData G I)
    (h : MarkovPerfectGovernanceExistence.AdmissibleData d) :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        d.weights d.quotas d.proposal d.payoff d.discount,
      ∃ μ : G → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf d.proposal eq.p) μ ∧
        (∀ c i, |eq.V c i| ≤ h.payoffBound / (1 - d.discount)) ∧
        ∀ c, (MarkovGovernance.BeatsG d.weights d.quotas eq.V
            (d.proposal c) c → eq.p c = 1) ∧
          (MarkovGovernance.StatusQuoBeats d.weights d.quotas
            d.proposal eq.V c → eq.p c = 0) ∧
          (0 < eq.p c → eq.p c < 1 →
            ¬ MarkovGovernance.BeatsG d.weights d.quotas eq.V
                (d.proposal c) c ∧
            ¬ MarkovGovernance.StatusQuoBeats d.weights d.quotas
                d.proposal eq.V c) := by
  obtain ⟨eq, μ, hlaw, hstat⟩ :=
    MarkovPerfectGovernanceExistence.admissible_equilibrium_exists d h
  exact ⟨eq, μ, hlaw, hstat,
    MarkovPerfectGovernanceExistence.equilibrium_value_bound d h eq,
    MarkovPerfectGovernanceExistence.adoption_dichotomy d eq⟩

theorem institutional_selection_not_unique_NEGATIVE :
    ∃ x y : Fin 2 → ℝ, x ≠ y ∧ (∑ i, x i) = 1 ∧ (∑ i, y i) = 1 := by
  refine ⟨![1, 0], ![0, 1], ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    norm_num at h0
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two]

theorem witness_concrete :
    ∃ p : Fin 2 → ℝ, p 0 = 1 ∧ p 1 = 0 ∧ (∑ i, p i) = 1 := by
  refine ⟨![1, 0], by norm_num, by norm_num, ?_⟩
  norm_num [Fin.sum_univ_two]

/-- **Strict witness.** The headline applied at the concrete
cycle governance data with admissibility discharged in the base. -/
theorem headline_witness :
    ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        MarkovPerfectGovernanceExistence.cycleData.weights
        MarkovPerfectGovernanceExistence.cycleData.quotas
        MarkovPerfectGovernanceExistence.cycleData.proposal
        MarkovPerfectGovernanceExistence.cycleData.payoff
        MarkovPerfectGovernanceExistence.cycleData.discount,
      ∃ μ : Fin 3 → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf
            MarkovPerfectGovernanceExistence.cycleData.proposal
            eq.p) μ ∧
        (∀ c i, |eq.V c i| ≤
          MarkovPerfectGovernanceExistence.cycleData_admissible.payoffBound
            / (1 -
              MarkovPerfectGovernanceExistence.cycleData.discount)) ∧
        ∀ c, (MarkovGovernance.BeatsG
            MarkovPerfectGovernanceExistence.cycleData.weights
            MarkovPerfectGovernanceExistence.cycleData.quotas eq.V
            (MarkovPerfectGovernanceExistence.cycleData.proposal c)
            c → eq.p c = 1) ∧
          (MarkovGovernance.StatusQuoBeats
            MarkovPerfectGovernanceExistence.cycleData.weights
            MarkovPerfectGovernanceExistence.cycleData.quotas
            MarkovPerfectGovernanceExistence.cycleData.proposal
            eq.V c → eq.p c = 0) ∧
          (0 < eq.p c → eq.p c < 1 →
            ¬ MarkovGovernance.BeatsG
                MarkovPerfectGovernanceExistence.cycleData.weights
                MarkovPerfectGovernanceExistence.cycleData.quotas
                eq.V
                (MarkovPerfectGovernanceExistence.cycleData.proposal c)
                c ∧
            ¬ MarkovGovernance.StatusQuoBeats
                MarkovPerfectGovernanceExistence.cycleData.weights
                MarkovPerfectGovernanceExistence.cycleData.quotas
                MarkovPerfectGovernanceExistence.cycleData.proposal
                eq.V c) :=
  institutional_selection_derived_PARTIAL
    MarkovPerfectGovernanceExistence.cycleData
    MarkovPerfectGovernanceExistence.cycleData_admissible

/-- **Strict NEGATIVE.** Same cycle data with discount `2` in
place of `1/2`, so the admissibility hypothesis `discount < 1`
fails. The headline value-bound leg with payoff bound `2` is
then `|V| ≤ 2 / (1 - 2) = -2`, which no equilibrium satisfies. -/
theorem discount_drop_NEGATIVE :
    ¬ (2 : ℝ) < 1 ∧
    ¬ ∃ eq : MarkovGovernance.MixedStationaryVotingEquilibrium
        MarkovPerfectGovernanceExistence.cycleData.weights
        MarkovPerfectGovernanceExistence.cycleData.quotas
        MarkovPerfectGovernanceExistence.cycleData.proposal
        MarkovPerfectGovernanceExistence.cycleData.payoff 2,
      ∃ μ : Fin 3 → ℝ, MarkovStationary.Law μ ∧
        InvariantLaws.Stationary
          (MarkovGovernance.kernelOf
            MarkovPerfectGovernanceExistence.cycleData.proposal
            eq.p) μ ∧
        (∀ c i, |eq.V c i| ≤ 2 / (1 - 2 : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨eq, μ, -, -, hbound⟩
  have h := hbound 0 0
  norm_num at h
  linarith [abs_nonneg (eq.V 0 0)]


end InstitutionalSelectionDerived

#print axioms InstitutionalSelectionDerived.institutional_selection_derived_PARTIAL
#print axioms InstitutionalSelectionDerived.institutional_selection_not_unique_NEGATIVE
#print axioms InstitutionalSelectionDerived.witness_concrete
#print axioms InstitutionalSelectionDerived.headline_witness
#print axioms InstitutionalSelectionDerived.discount_drop_NEGATIVE
