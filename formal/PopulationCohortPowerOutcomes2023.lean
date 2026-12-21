/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IntergenerationalPowerTransmission2022

/-!
# Population and cohort power outcomes (Stage 2023, Wave VIII)

Plan: preserve differences across demographic, income and
cohort groups. The cohort outcome is the vector of
per-member option counts, not its aggregate: two cohorts
with equal aggregate option counts and different vectors
are different outcomes, and the aggregate map is proved
many-to-one on the exhibit (translation loss, ROIE
Section 6). Composition: Stage 2020 Omega per member,
Stage 2018 within/between distinction at cohort level,
Stage 2022 children as cohort members in the witness.

**Status: PARTIAL (conditional).** Cohort arithmetic
proved in-model over supplied membership; demographic
measurement, cohort formation and empirical outcomes are
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- A population cohort: label and member profiles.
Membership supplied; no field states any outcome. -/
structure Cohort where
  label : Nat
  members : List ActorPowerProfile
  deriving DecidableEq, Repr

/-- Option count of one member: size of their Omega. -/
def profileOptionCount (p : ActorPowerProfile) : Nat :=
  (Omega p.determinants).length

/-- Cohort outcome vector: per-member option counts, in
member order. Differences are preserved here. -/
def cohortOptionCounts (c : Cohort) : List Nat :=
  c.members.map profileOptionCount

/-- Cohort aggregate: sum of the outcome vector. Lossy;
the headline exhibits the loss. -/
def cohortAggregate (c : Cohort) : Nat :=
  (cohortOptionCounts c).sum

/-- Mid profile: canonical except time below the wait
threshold, so Omega has five options. -/
def midProfile (a : Actor) : ActorPowerProfile :=
  ⟨a, ActorKind.individual, ⟨30, 10, 10, 10, 10, 5⟩⟩

/-- Cohort A: farmer (six options) and pressed (four). -/
def cohortA : Cohort :=
  ⟨1, [farmerProfile, pressedProfile]⟩

/-- Cohort B: two mid profiles (five options each). -/
def cohortB : Cohort :=
  ⟨2, [midProfile farmer, midProfile ⟨2⟩]⟩

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): equal
cohort aggregates (10 = 10), different outcome vectors
([6, 4] against [5, 5]); cohort A contains a member
without invest, every cohort B member holds invest.
The aggregate preserves neither the vector nor who
lacks the option. -/
theorem populationCohortPowerOutcomes2023_canonical_check_PARTIAL :
    cohortAggregate cohortA = cohortAggregate cohortB ∧
      cohortOptionCounts cohortA = [6, 4] ∧
      cohortOptionCounts cohortB = [5, 5] ∧
      cohortOptionCounts cohortA ≠ cohortOptionCounts cohortB ∧
      FutureOption.invest ∉ Omega pressedProfile.determinants ∧
      FutureOption.invest ∈
        Omega (midProfile farmer).determinants := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Witness (Test A): children of Stage 2022 as a cohort
-- farmer's child six options, pressed child five (no
invest) -- with the cohort A/B aggregate equality leg. -/
theorem witness_2023 :
    cohortOptionCounts
        ⟨3, [⟨farmer, ActorKind.individual,
                childDeterminants farmerProfile.determinants
                  canonicalTransmission⟩,
              ⟨⟨2⟩, ActorKind.individual,
                childDeterminants pressedProfile.determinants
                  canonicalTransmission⟩]⟩ = [6, 5] ∧
      cohortAggregate cohortA = cohortAggregate cohortB := by
  refine ⟨by decide,
    populationCohortPowerOutcomes2023_canonical_check_PARTIAL.1⟩

/-- NEGATIVE (Test B, dropped hypothesis named:
disaggregation). Drop the outcome vector for the
aggregate and cohorts A and B become indistinguishable
although their members' feasible futures differ --
aggregate equality does not imply cohort equality. -/
theorem cohort_leg_drop_NEGATIVE :
    cohortAggregate cohortA = cohortAggregate cohortB ∧
      cohortOptionCounts cohortA ≠
        cohortOptionCounts cohortB ∧
      cohortA.members.length = cohortB.members.length := by
  refine ⟨by decide, by decide, by decide⟩

/-- Hollow audit (Test D): the outcome vector is not a
supplied field. Same aggregate and same cohort size;
member determinants alone flip the vector. -/
theorem cohort_not_supplied_hollow :
    cohortOptionCounts cohortA = [6, 4] ∧
      cohortOptionCounts cohortB = [5, 5] ∧
      cohortAggregate cohortA = cohortAggregate cohortB := by
  refine ⟨by decide, by decide, by decide⟩

/-- Capability-pressed profile: canonical except capability
zero, so train and appeal close while invest stays open;
four options, a different four from `pressedProfile`. -/
def capabilityPressedProfile (a : Actor) : ActorPowerProfile :=
  ⟨a, ActorKind.individual, ⟨30, 10, 0, 10, 10, 30⟩⟩

/-- General headline (Stage 2023, true generalisation,
PARTIAL): for ANY cohort labels, ANY four member profiles
`p q` against `r s` and ANY future option `o`, under the
named conditions that the two cohorts' option counts sum
to the same aggregate (`hagg`), the first member of the
first cohort has strictly fewer options than the first
member of the second (`hgap`), `o` is outside `p`'s Omega
(`hlack`, Stage 2020) and inside both `r`'s and `s`'s
Omega (`hholdr`, `hholds`), the cohort aggregates are
equal while the preserved outcome vectors differ, and the
aggregate equality forces the compensating strict gap
`s` below `q`: equal aggregates redistribute who lacks
options, they do not preserve the distribution. The
closed canonical conjunction is retained only as the
witness check
`populationCohortPowerOutcomes2023_canonical_check_PARTIAL`.
PARTIAL: membership and determinants are supplied;
demographic measurement, cohort formation and empirical
outcomes remain OPEN. -/
theorem populationCohortPowerOutcomes2023_PARTIAL
    (labelA labelB : Nat) (p q r s : ActorPowerProfile)
    (o : FutureOption)
    (hagg : profileOptionCount p + profileOptionCount q =
      profileOptionCount r + profileOptionCount s)
    (hgap : profileOptionCount p < profileOptionCount r)
    (hlack : o ∉ Omega p.determinants)
    (hholdr : o ∈ Omega r.determinants)
    (hholds : o ∈ Omega s.determinants) :
    cohortAggregate ⟨labelA, [p, q]⟩ =
        cohortAggregate ⟨labelB, [r, s]⟩ ∧
      cohortOptionCounts ⟨labelA, [p, q]⟩ =
        [profileOptionCount p, profileOptionCount q] ∧
      cohortOptionCounts ⟨labelB, [r, s]⟩ =
        [profileOptionCount r, profileOptionCount s] ∧
      cohortOptionCounts ⟨labelA, [p, q]⟩ ≠
        cohortOptionCounts ⟨labelB, [r, s]⟩ ∧
      profileOptionCount s < profileOptionCount q ∧
      o ∉ Omega p.determinants ∧
      o ∈ Omega r.determinants ∧
      o ∈ Omega s.determinants ∧
      (⟨labelA, [p, q]⟩ : Cohort).members.length =
        (⟨labelB, [r, s]⟩ : Cohort).members.length := by
  refine ⟨?_, rfl, rfl, ?_, by omega, hlack, hholdr, hholds,
    rfl⟩
  · simp only [cohortAggregate, cohortOptionCounts,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero]
    exact hagg
  · intro h
    simp [cohortOptionCounts] at h
    omega

/-- Witness (Test A): the canonical cohorts' members with
the pressed member first -- pressed (four options, no
invest) and farmer (six) against two mid profiles (five
each, invest held); every headline hypothesis holds and
the headline is applied. -/
theorem populationCohortPowerOutcomes2023_PARTIAL_witness :
    ∃ (labelA labelB : Nat) (p q r s : ActorPowerProfile)
      (o : FutureOption),
      profileOptionCount p + profileOptionCount q =
          profileOptionCount r + profileOptionCount s ∧
        profileOptionCount p < profileOptionCount r ∧
        o ∉ Omega p.determinants ∧
        o ∈ Omega r.determinants ∧
        o ∈ Omega s.determinants ∧
        (cohortAggregate ⟨labelA, [p, q]⟩ =
            cohortAggregate ⟨labelB, [r, s]⟩ ∧
          cohortOptionCounts ⟨labelA, [p, q]⟩ =
            [profileOptionCount p, profileOptionCount q] ∧
          cohortOptionCounts ⟨labelB, [r, s]⟩ =
            [profileOptionCount r, profileOptionCount s] ∧
          cohortOptionCounts ⟨labelA, [p, q]⟩ ≠
            cohortOptionCounts ⟨labelB, [r, s]⟩ ∧
          profileOptionCount s < profileOptionCount q ∧
          o ∉ Omega p.determinants ∧
          o ∈ Omega r.determinants ∧
          o ∈ Omega s.determinants ∧
          (⟨labelA, [p, q]⟩ : Cohort).members.length =
            (⟨labelB, [r, s]⟩ : Cohort).members.length) :=
  ⟨1, 2, pressedProfile, farmerProfile, midProfile farmer,
    midProfile ⟨2⟩, FutureOption.invest, by decide, by decide,
    by decide, by decide, by decide,
    populationCohortPowerOutcomes2023_PARTIAL 1 2 pressedProfile
      farmerProfile (midProfile farmer) (midProfile ⟨2⟩)
      FutureOption.invest (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩

/-- NEGATIVE (Test B, dropped hypothesis: the strict count
gap, `hgap`). Same model: aggregate equality and the
option lack/hold conditions all hold -- pressed lacks
invest, the capability-pressed profile and the farmer
hold it -- but with equal first-member counts (four
against four, a different four) the outcome vectors and
aggregates coincide. Who lacks which option is not read
off the counts alone. -/
theorem populationCohortPowerOutcomes2023_general_NEGATIVE :
    profileOptionCount pressedProfile +
          profileOptionCount farmerProfile =
        profileOptionCount (capabilityPressedProfile farmer) +
          profileOptionCount farmerProfile ∧
      ¬ profileOptionCount pressedProfile <
          profileOptionCount (capabilityPressedProfile farmer) ∧
      FutureOption.invest ∉ Omega pressedProfile.determinants ∧
      FutureOption.invest ∈
        Omega (capabilityPressedProfile farmer).determinants ∧
      FutureOption.invest ∈ Omega farmerProfile.determinants ∧
      cohortOptionCounts ⟨1, [pressedProfile, farmerProfile]⟩ =
        cohortOptionCounts
          ⟨2, [capabilityPressedProfile farmer, farmerProfile]⟩ ∧
      cohortAggregate ⟨1, [pressedProfile, farmerProfile]⟩ =
        cohortAggregate
          ⟨2, [capabilityPressedProfile farmer, farmerProfile]⟩ := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

end PowerDistribution

#print axioms PowerDistribution.populationCohortPowerOutcomes2023_canonical_check_PARTIAL
#print axioms PowerDistribution.witness_2023
#print axioms PowerDistribution.cohort_leg_drop_NEGATIVE
#print axioms PowerDistribution.cohort_not_supplied_hollow
#print axioms PowerDistribution.populationCohortPowerOutcomes2023_PARTIAL
#print axioms PowerDistribution.populationCohortPowerOutcomes2023_PARTIAL_witness
#print axioms PowerDistribution.populationCohortPowerOutcomes2023_general_NEGATIVE
