# Overlap audit — Stages 2017-2024 (Wave VIII)

Exact reuse (import/compose, never rederived):
- Stage 1996 `TemporalHousehold`, `CanWait`, `MustSellNow`,
  `FeasibleOptions`, `reserveHousehold`, `pressedHousehold`,
  `temporalOptionSettingPower1996_PARTIAL` — temporal leg;
  bridged to Omega in Stage 2020 (`temporalDeterminants`,
  `omega_wait_iff_canWait`), not redefined or identified.
- Stages 1861-1864 `InstitutionalViability`,
  `canonicalInstitutionalState`, `witness_1864` — institutional
  viability leg in Stages 2017/2024; population option
  viability (2024) is a distinct, named predicate, and the
  capstone proves the two do not collapse.
- Compiled Stage 1992 `InstitutionalPowerCapstone1992` cone and
  Stage 1817 `RecognizedClaim`/`witness_1817` — canonical path
  (same `Actor`, `farmer`, herd claim, rulebook).
- Within the wave: 2017 determinants/dominance/`totalWealth`
  reused by 2018-2024; 2020 `omega_mono` reused by 2021/2022;
  2019 exercise legs reused by 2021/2024.

Duplicates bridged, not duplicated:
- Stage 1968 `PowerArchitecture.Dominates` (16-domain profiles)
  vs `DeterminantDominates` (six option determinants): distinct
  types, distinct names, no identification theorem claimed.
- Stage 1996 `FeasibleOptions` (wait/sell/refuse from reserves)
  vs Stage 2020 `Omega` (six options from W,R,C,A,H,T): bridge
  theorem on the wait leg only; sellNow/refuse not identified.
- Aggregate sums (`totalWealth`, `cohortAggregate`,
  `aggregateOutput`) are one aggregation reused, with its
  translation loss exhibited (2017, 2023), not three notions.

New objects (no prior counterpart in 1813-2016 drafts checked):
`ActorKind`, `OptionDeterminants`, `ActorPowerProfile`,
`PowerGroup`/`UniformWithin`, `HasFormalRight`/`CanExercise`,
`FutureOption`/`availableBool`/`Omega`/`OmegaAt`,
`expandAccess`/`forecloseAccess`, `TransmissionParams`/
`childDeterminants`, `Cohort`/`cohortOptionCounts`,
`PopulationViable`, `PowerConversionCapstone2008Headline + PowerNetworkCapstone2016Headline`,
`SocialReproduction1997Headline + SocialTemporalCapstone2000Headline`.

Not imported (uncompiled at drafting time): Stage 2008
`PowerConversionCapstone`, Stage 2016 `PowerNetworkCapstone`,
Stage 1997 `SocialReproductionMechanisms`, Stage 2000 capstone.
Interface + rewire notes in Stages 2017 and 2022; no statement
in 2017-2023 depends on them.

Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL
unchanged. No repo edit, push, merge, CI or publish.

## Rewire correction (2026-12-19, 7.7 VIII→VI/VII)

Supersedes every drafting-time statement above that a predecessor capstone was uncompiled, absent, undrafted or not imported, and every interface/rewire-owed statement for this wave. `PowerDistributionAcrossActors2017` imports `PowerConversionCapstone2008` and `PowerNetworkCapstone2016`; `PriorPowerInterface` is deleted and both headlines composed in the 2017 witness and as Stage 2024's final conjunct. `IntergenerationalPowerTransmission2022` imports `SocialReproductionMechanisms1997` and `SocialTemporalPowerCapstone2000`; `PriorReproductionInterface` is deleted and both headlines composed in the 2022 witness. Bridge witness/NEGATIVE/hollow and qualified axiom audits at 2017/2022. Wave VIII joined to IV, V, VI, VII. PARTIAL, counts 0/2/10. Fields 5/8/11/13/15/18 of the 18-field specification are updated by this correction: composition is now by the named real capstone headlines, translation loss is as stated here, and changed statements are exactly the rewire legs named here. No label upgrade; no push, CI, merge or publish.
