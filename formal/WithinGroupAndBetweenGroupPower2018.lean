/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import PowerDistributionAcrossActors2017

/-!
# Within-group and between-group power (Stage 2018, Wave VIII)

Plan: distinguish distribution inside groups from
differences between groups. Equal group totals can hide
unequal within-group distribution, and uniform groups can
differ between groups; neither leg implies the other.
Composition: Stage 2017 profiles, dominance and
`totalWealth` on the same canonical actors. Part VII
negative: aggregate equality does not imply distributional
equality, inside or between groups.

**Status: PARTIAL (conditional).** Group arithmetic proved
in-model over supplied membership and determinant indices;
group formation, membership endogeneity and measurement
are OPEN. Counts 0/2/10 unchanged. Merged to main;
not a tagged release.
-/

namespace PowerDistribution

open InstitutionalAccessControl SocialTemporalPower

/-- A group of actor profiles. Membership supplied, not
derived; no field states any distribution conclusion. -/
structure PowerGroup where
  label : Nat
  members : List ActorPowerProfile
  deriving DecidableEq, Repr

/-- Group aggregate wealth (Stage 2017 aggregation). -/
def groupWealth (g : PowerGroup) : Nat :=
  totalWealth g.members

/-- Uniform within-group wealth distribution. -/
def UniformWithin (g : PowerGroup) : Prop :=
  ∀ p ∈ g.members, ∀ q ∈ g.members,
    p.determinants.wealth = q.determinants.wealth

instance (g : PowerGroup) : Decidable (UniformWithin g) :=
  inferInstanceAs (Decidable
    (∀ p ∈ g.members, ∀ q ∈ g.members,
      p.determinants.wealth = q.determinants.wealth))

/-- Profile with given actor and wealth, canonical other
determinants, for group exhibits. -/
def wealthProfile (a : Actor) (w : Nat) :
    ActorPowerProfile :=
  ⟨a, ActorKind.individual, ⟨w, 10, 10, 10, 10, 30⟩⟩

/-- Unequal inside, total 100. -/
def groupUnequal : PowerGroup :=
  ⟨1, [wealthProfile farmer 60, wealthProfile ⟨2⟩ 40]⟩

/-- Uniform inside, same total 100. -/
def groupUniform : PowerGroup :=
  ⟨2, [wealthProfile farmer 50, wealthProfile ⟨2⟩ 50]⟩

/-- Uniform inside, lower total 40. -/
def groupUniformLow : PowerGroup :=
  ⟨3, [wealthProfile farmer 20, wealthProfile ⟨2⟩ 20]⟩

/-- Decomposition, generally: aggregate wealth of a joined
distribution is the sum of the parts. Aggregation
decomposes; distribution does not follow from it. -/
theorem totalWealth_append (a b : List ActorPowerProfile) :
    totalWealth (a ++ b) = totalWealth a + totalWealth b := by
  simp [totalWealth, List.map_append, List.sum_append]

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model):
equal between-group totals (100 = 100) with unequal
within-group distribution in one group and uniform in the
other; and uniform within both groups with unequal
between-group totals (100 against 40). Within and between
are independent legs. -/
theorem withinGroupAndBetweenGroupPower2018_canonical_check_PARTIAL :
    groupWealth groupUnequal = groupWealth groupUniform ∧
      ¬ UniformWithin groupUnequal ∧
      UniformWithin groupUniform ∧
      UniformWithin groupUniformLow ∧
      groupWealth groupUniform ≠ groupWealth groupUniformLow ∧
      groupUnequal.members.length =
        groupUniform.members.length := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, rfl⟩

/-- Witness (Test A): Stage 2017 distribution decomposed
into its first two and last two profiles by the general
decomposition theorem, with the farmer dominating the
pressed profile inside the first part. -/
theorem witness_2018 :
    totalWealth distribution2017 =
        totalWealth [farmerProfile, pressedProfile] +
          totalWealth [firmProfile, institutionProfile] ∧
      DeterminantDominates farmerProfile.determinants
        pressedProfile.determinants ∧
      groupWealth groupUnequal = 100 :=
  ⟨totalWealth_append [farmerProfile, pressedProfile]
      [firmProfile, institutionProfile],
    powerDistributionAcrossActors2017_canonical_check_PARTIAL.2.2.2.1,
    by decide⟩

/-- NEGATIVE (Test B, dropped hypothesis named:
uniformity). Drop within-group uniformity and equal
between-group totals coexist with a 60/40 split; drop
between-group equality and uniformity coexists with a
100/40 gap. Neither aggregate leg certifies the other. -/
theorem group_leg_drop_NEGATIVE :
    groupWealth groupUnequal = groupWealth groupUniform ∧
      ¬ UniformWithin groupUnequal ∧
      UniformWithin groupUniform ∧
      UniformWithin groupUniformLow ∧
      groupWealth groupUniformLow < groupWealth groupUniform := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide⟩

/-- Hollow audit (Test D): uniformity is not a supplied
field. Same actors, same group total 100; the member
wealths alone flip uniformity. -/
theorem group_not_supplied_hollow :
    UniformWithin groupUniform ∧
      ¬ UniformWithin groupUnequal ∧
      groupWealth groupUniform = groupWealth groupUnequal := by
  refine ⟨by decide, by decide, by decide⟩

/-- General headline (Stage 2018, true generalisation,
PARTIAL): for ANY three group labels and ANY six actor
profiles, read as three two-member groups, under the
named conditions `hUnequalWithin` (the first group's two
member wealths differ), `hUniformWithin` (the second
group's member wealths are equal), `hUniformLowWithin`
(the third group's member wealths are equal),
`hEqualTotals` (the first two groups' member wealths sum
equally) and `hUnequalTotals` (the third group's member
wealths do not sum to the second group's): the first two
groups have equal between-group totals while the first is
not uniform within and the second is; the third group is
uniform within while its between-group total differs
from the second group's; the first two groups have equal
member counts; and the joined distribution's aggregate
wealth decomposes as the sum of the first two groups'
aggregates (Stage 2017 `totalWealth_append` composed).
Within-group and between-group distribution are
independent legs: neither aggregate equality nor
uniformity certifies the other. The closed canonical
conjunction is retained only as the witness check
`withinGroupAndBetweenGroupPower2018_canonical_check_PARTIAL`.
PARTIAL: group formation, membership endogeneity and
measurement remain OPEN; membership is supplied. -/
theorem withinGroupAndBetweenGroupPower2018_PARTIAL
    (labelUnequal labelUniform labelUniformLow : Nat)
    (p1 p2 q1 q2 r1 r2 : ActorPowerProfile)
    (hUnequalWithin :
      p1.determinants.wealth ≠ p2.determinants.wealth)
    (hUniformWithin :
      q1.determinants.wealth = q2.determinants.wealth)
    (hUniformLowWithin :
      r1.determinants.wealth = r2.determinants.wealth)
    (hEqualTotals :
      p1.determinants.wealth + p2.determinants.wealth =
        q1.determinants.wealth + q2.determinants.wealth)
    (hUnequalTotals :
      r1.determinants.wealth + r2.determinants.wealth ≠
        q1.determinants.wealth + q2.determinants.wealth) :
    groupWealth ⟨labelUnequal, [p1, p2]⟩ =
        groupWealth ⟨labelUniform, [q1, q2]⟩ ∧
      ¬ UniformWithin ⟨labelUnequal, [p1, p2]⟩ ∧
      UniformWithin ⟨labelUniform, [q1, q2]⟩ ∧
      UniformWithin ⟨labelUniformLow, [r1, r2]⟩ ∧
      groupWealth ⟨labelUniformLow, [r1, r2]⟩ ≠
        groupWealth ⟨labelUniform, [q1, q2]⟩ ∧
      [p1, p2].length = [q1, q2].length ∧
      totalWealth ([p1, p2] ++ [q1, q2]) =
        totalWealth [p1, p2] + totalWealth [q1, q2] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl,
    totalWealth_append [p1, p2] [q1, q2]⟩
  · simp [groupWealth, totalWealth, profileWealth,
      hEqualTotals]
  · intro hUniform
    apply hUnequalWithin
    exact hUniform p1 (by simp) p2 (by simp)
  · intro p hp q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false]
      at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp [hUniformWithin]
  · intro p hp q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false]
      at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp [hUniformLowWithin]
  · simp [groupWealth, totalWealth, profileWealth,
      hUnequalTotals]

/-- Witness (Test A): canonical unequal 60/40, uniform
50/50 and uniform-low 20/20 groups; every headline
hypothesis holds and the headline is applied. -/
theorem withinGroupAndBetweenGroupPower2018_PARTIAL_witness :
    ∃ (labelUnequal labelUniform labelUniformLow : Nat)
      (p1 p2 q1 q2 r1 r2 : ActorPowerProfile),
      p1.determinants.wealth ≠ p2.determinants.wealth ∧
        q1.determinants.wealth = q2.determinants.wealth ∧
        r1.determinants.wealth = r2.determinants.wealth ∧
        p1.determinants.wealth + p2.determinants.wealth =
          q1.determinants.wealth + q2.determinants.wealth ∧
        r1.determinants.wealth + r2.determinants.wealth ≠
          q1.determinants.wealth + q2.determinants.wealth ∧
        (groupWealth ⟨labelUnequal, [p1, p2]⟩ =
            groupWealth ⟨labelUniform, [q1, q2]⟩ ∧
          ¬ UniformWithin ⟨labelUnequal, [p1, p2]⟩ ∧
          UniformWithin ⟨labelUniform, [q1, q2]⟩ ∧
          UniformWithin ⟨labelUniformLow, [r1, r2]⟩ ∧
          groupWealth ⟨labelUniformLow, [r1, r2]⟩ ≠
            groupWealth ⟨labelUniform, [q1, q2]⟩ ∧
          [p1, p2].length = [q1, q2].length ∧
          totalWealth ([p1, p2] ++ [q1, q2]) =
            totalWealth [p1, p2] + totalWealth [q1, q2]) :=
  ⟨1, 2, 3, wealthProfile farmer 60, wealthProfile ⟨2⟩ 40,
    wealthProfile farmer 50, wealthProfile ⟨2⟩ 50,
    wealthProfile farmer 20, wealthProfile ⟨2⟩ 20,
    by decide, by decide, by decide, by decide, by decide,
    withinGroupAndBetweenGroupPower2018_PARTIAL 1 2 3
      (wealthProfile farmer 60) (wealthProfile ⟨2⟩ 40)
      (wealthProfile farmer 50) (wealthProfile ⟨2⟩ 50)
      (wealthProfile farmer 20) (wealthProfile ⟨2⟩ 20)
      (by decide) (by decide) (by decide) (by decide)
      (by decide)⟩

/-- NEGATIVE (Test B, dropped hypothesis: equal
between-group totals, `hEqualTotals`). Same canonical
model with the uniform group at 40/40 instead of 50/50:
within-group inequality, both uniformities and unequal
low totals still hold, but the totals no longer match
and the headline's equal-totals leg fails -- uniformity
within does not certify equality between. -/
theorem withinGroupAndBetweenGroupPower2018_general_NEGATIVE :
    (wealthProfile farmer 60).determinants.wealth ≠
        (wealthProfile ⟨2⟩ 40).determinants.wealth ∧
      (wealthProfile farmer 40).determinants.wealth =
        (wealthProfile ⟨2⟩ 40).determinants.wealth ∧
      (wealthProfile farmer 20).determinants.wealth =
        (wealthProfile ⟨2⟩ 20).determinants.wealth ∧
      ¬ (wealthProfile farmer 60).determinants.wealth +
            (wealthProfile ⟨2⟩ 40).determinants.wealth =
          (wealthProfile farmer 40).determinants.wealth +
            (wealthProfile ⟨2⟩ 40).determinants.wealth ∧
      (wealthProfile farmer 20).determinants.wealth +
            (wealthProfile ⟨2⟩ 20).determinants.wealth ≠
        (wealthProfile farmer 40).determinants.wealth +
          (wealthProfile ⟨2⟩ 40).determinants.wealth ∧
      groupWealth groupUnequal ≠
        groupWealth
          ⟨2, [wealthProfile farmer 40,
            wealthProfile ⟨2⟩ 40]⟩ := by
  refine ⟨by decide, by decide, by decide, by decide,
    by decide, by decide⟩

end PowerDistribution

#print axioms PowerDistribution.totalWealth_append
#print axioms PowerDistribution.withinGroupAndBetweenGroupPower2018_canonical_check_PARTIAL
#print axioms PowerDistribution.witness_2018
#print axioms PowerDistribution.group_leg_drop_NEGATIVE
#print axioms PowerDistribution.group_not_supplied_hollow
#print axioms PowerDistribution.withinGroupAndBetweenGroupPower2018_PARTIAL
#print axioms PowerDistribution.withinGroupAndBetweenGroupPower2018_PARTIAL_witness
#print axioms PowerDistribution.withinGroupAndBetweenGroupPower2018_general_NEGATIVE
