/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import AIPlatformAndVerificationPowerCaseStudy2037
import MaterialPowerCapstone1976

/-!
# Productive infrastructure power case study (Stage 2038)

Plan: examine land, energy, compute, production and
infrastructure dependencies. Demonstrations 1, 3 and 4 give
the case shape: an enterprise may own equipment yet depend
on finance, energy, transport, digital infrastructure,
customer access and legal recognition; land becomes finance
only through valuation, recognition and institutional access;
productive-asset evidence helps only if verification does
not concentrate all information in one institution.
Empirical boundary: conditional implications inside the
specified model only. Nothing is claimed about any real
land market, energy system, compute provider or enterprise,
and no data or simulation number is presented as proved.

Overlap audit (exact): material domains, essential-
infrastructure access/exclusion, critical dependency and
title-versus-effective-control are Stage 1976
`materialPowerCapstone1976_canonical_check_PARTIAL` (composing 1969-1975),
imported compiled and composed in the headline. This stage
adds the case-study requirements layer (which dependencies a
study must declare, including alternative routes) -- bridge,
not a second ownership, infrastructure or dependency system
(Part V). Financial-gate legs arrive through Stage 2036.

**Status: PARTIAL.** Conditional case implications proved
in-model; real dependency structure and substitutability are
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerEmpirical

open InstitutionalAccessControl MaterialPower

/-- What a productive-infrastructure case study must declare:
land, energy, compute and production controllers, the
dependency and valuation/recognition rules, and whether an
alternative route exists for each essential input. Slots are
stipulated placeholders for a study specification. -/
structure InfrastructureCase where
  landControllerId : Nat
  energyControllerId : Nat
  computeControllerId : Nat
  productionControllerId : Nat
  valuationRuleId : Nat
  dependencyRuleId : Nat
  alternativeRoute : Bool
  essentialDependency : Bool
  deriving DecidableEq, Repr

/-- Case-specification readiness, computed leg by leg: every
controller and rule named, and substitutability explicitly
declared either way -- an undeclared alternative route is a
specification gap, here represented by readiness requiring
the declaration leg to be present as a named route. -/
def InfrastructureCaseReady (c : InfrastructureCase) : Bool :=
  (c.landControllerId != 0) && (c.energyControllerId != 0) &&
    (c.computeControllerId != 0) &&
    (c.productionControllerId != 0) &&
    (c.valuationRuleId != 0) && (c.dependencyRuleId != 0) &&
    c.alternativeRoute

/-- Canonical placeholder case specification: essential
dependency present, alternative route declared. -/
def canonicalInfrastructureCase2038 : InfrastructureCase :=
  ⟨1, 2, 3, 4, 5, 6, true, true⟩

/-- Headline (PARTIAL as a stage, proved in-model, conditional
throughout): the case specification is complete; in the
specified model the registry has compute access but not
platform access, financing dependency is critical while
platform dependency is not, and title without effective
control coexists with another actor's effective control
(Stage 1976) -- ownership is not equivalent to effective
control (plan Wave II key theorem target); the financial
gate leg (Stage 2036) and identified design (Stage 2035)
are in place. No real infrastructure is described. -/
theorem productiveInfrastructurePowerCaseStudy2038_PARTIAL :
    InfrastructureCaseReady canonicalInfrastructureCase2038 =
        true ∧
      HasAccess computeControl registry ∧
      ¬ HasAccess platformControl registry ∧
      CriticalDependency financingDependency ∧
      ¬ CriticalDependency platformDependency ∧
      HasTitle canonicalControlArrangement registry ∧
      ¬ EffectiveControl canonicalControlArrangement registry ∧
      EffectiveControl canonicalControlArrangement bank ∧
      IdentifiedDesign canonicalDesign2035 = true := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hCompute, hPlatform,
    hCritFin, hCritPlat, hTitle, hNoControl, hControl, -, -,
    -⟩ := materialPowerCapstone1976_canonical_check_PARTIAL
  exact ⟨rfl, hCompute, hPlatform, hCritFin, hCritPlat, hTitle,
    hNoControl, hControl,
    powerCausalIdentification2035_PARTIAL.1⟩

/-- Witness (Test A): headline applied -- compute access
without platform access, title without control. -/
theorem witness_2038 :
    InfrastructureCaseReady canonicalInfrastructureCase2038 =
        true ∧
      HasAccess computeControl registry ∧
      ¬ HasAccess platformControl registry ∧
      ¬ EffectiveControl canonicalControlArrangement registry :=
  ⟨productiveInfrastructurePowerCaseStudy2038_PARTIAL.1,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.1,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.2.1,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.2.2.2.2.2.1⟩

/-- NEGATIVE (Test B, dropped legs named): drop the declared
alternative route and the case specification is not ready --
substitutability may not be assumed; and title alone does
not yield control in this same model, so a study recording
only ownership would misread who effectively controls the
enterprise (Demonstration 1's research question). -/
theorem infrastructure_leg_drop_NEGATIVE :
    InfrastructureCaseReady
        { canonicalInfrastructureCase2038 with
          alternativeRoute := false } = false ∧
      HasTitle canonicalControlArrangement registry ∧
      ¬ EffectiveControl canonicalControlArrangement registry ∧
      ¬ HasAccess platformControl registry :=
  ⟨rfl,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.2.2.2.2.1,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.2.2.2.2.2.1,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.2.1⟩

/-- Hollow audit (Test D): readiness and access are computed,
not supplied; flipping the alternative-route declaration
flips readiness, and compute access differs from platform
access for the same actor. -/
theorem infrastructure_case_not_supplied_hollow :
    InfrastructureCaseReady canonicalInfrastructureCase2038 ≠
        InfrastructureCaseReady
          { canonicalInfrastructureCase2038 with
            alternativeRoute := false } ∧
      HasAccess computeControl registry ∧
      ¬ HasAccess platformControl registry := by
  exact ⟨by decide,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.1,
    productiveInfrastructurePowerCaseStudy2038_PARTIAL.2.2.1⟩

#print axioms PowerEmpirical.productiveInfrastructurePowerCaseStudy2038_PARTIAL
#print axioms PowerEmpirical.infrastructure_leg_drop_NEGATIVE
#print axioms PowerEmpirical.witness_2038

end PowerEmpirical
