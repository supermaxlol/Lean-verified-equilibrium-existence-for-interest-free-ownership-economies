# Overlap audit — Phase I rebuild 1869–1872

Author: Shehzad Ahmed. Date: 2026-12-19.
Governing plan read full verbatim:
`~/workspace/proactivity/FULL_PLAN_1813_1880_RECOVERED.md`, Phase I
"Endogenous rule-making and countervailing institutions", item-by-item
confirmed: 1869 RuleWritingInfluence (resources/organizational power
influence rule-making; participation distinct from disproportionate
control); 1870 L8InstitutionalInterventions (interventions targeting
wealth-to-influence conversion; effects derived and compared against
alternatives, not assumed); 1871 CountervailingCapacity (independent
information, civil oversight, administrative checks); 1872
EndogenousRuleTransition (R_{t+1} = Gamma(R_t, W_t, O_t, Q_t, P_t,
u_t^{L8}) through specified governance procedures; conditions preventing
wealth from automatically determining influence). Cross-cutting plan
requirements applied: four tests per stage, honest PARTIAL/OPEN, one
common institutional path, legitimacy a separate OPEN question.

## Exact A–H rebuild composition

All Phase A–H rebuild directories present and composed:
rebuild1813-1820 (A), rebuild1821-1828 (B), rebuild1829-1836 (C),
rebuild1837-1844 (D), rebuild1845-1852 (E), rebuild1853-1860 (F),
rebuild1861-1864 (G), rebuild1865-1868 (H). Stage 1869 imports
`InstitutionalAccessCapstone1864` (which carries A–G, including Phase F
via Stage 1860) and `InformationPowerAccumulation1868` (Phase H, which
carries A–E); the chain is then linear 1869 → 1870 → 1871 → 1872.
`compile.sh` puts every A–H rebuild oleans directory on LEAN_PATH and
uses the shared check lock. No A–H definition is redefined; duplicates
below are bridge/drop only.

## Per-stage reuse (exact module/theorem, applied in proof terms)

- 1869: 1865 `ControlResources`/`canonicalResources`/
  `convertWealthToInfra`/`convert_raises_infra`; 1866 `gateCount` and
  1867 `accessRent` via 1868 `informationPowerAccumulation1868_PARTIAL`;
  1868 `ruleInfluence`; 1852 `canonical_checks_and_balances`; 1861
  `canonical_institutional_viability`. New: `ruleWritingWeight`
  (org+info+infra; wealth excluded until converted, proved by
  `weight_wealth_invariant`/`convert_raises_weight`),
  participation vs majority-control predicates. Not a duplicate of
  1868 `ruleInfluence` (formal amendment count): hollow theorem shows
  weight 16 with zero amendment assignments and weight 12 with the one
  assignment.
- 1870: 1869 `ruleWritingWeight`/`convert_raises_weight`/headline legs;
  1865 conversion and profiles; 1868 `ruleInfluence` via 1869 headline.
  New: `L8Intervention` (none/cap/disclosure), `permittedSpend`,
  `recordedSpend`, `intervenedWeight`, exact cap gain bound and
  monotonicity, disclosure null weight effect. Alternatives compared on
  one conversion leg; presence, bindingness and effect separated.
- 1871: 1839 `IndependentOf`/`canonicalGovernance`/
  `capturedGovernance`/`nominal_not_independent_NEGATIVE`; 1851
  `gamma_canonical`/`gamma_misses_capture_NEGATIVE`; 1852
  `canonical_checks_and_balances`/`checks_balances_leg_drop_NEGATIVE`;
  1861 `canonical_institutional_viability`; 1865 checker/bank profiles;
  1869 `ruleWritingWeight`; 1870 `intervenedWeight`. New:
  `independentCheck` (proved exactly 1839 independence),
  independence-gated `oversightCapacity` (21 canonical, 0 captured),
  `independentInfoStock`.
- 1872: 1849 `AmendmentProposal`/`ValidAmendmentProcedure`/
  `canonicalAmendment`/`bankAmendment`/
  `canonical_amendment_procedure`/`unauthorized_amendment_NEGATIVE`;
  1848 `AppendOnly`/`canonical_archive_preservation`; 1869 weight and
  wealth invariance; 1870 intervention/`intervenedWeight`/
  `cap_bounds_gain`; 1871 `oversightCapacity`/headline/captured
  NEGATIVE; 1861 viability. New: `RuleTransitionState` with W_t/O_t as
  distinct profile components, Q_t explicit, P_t and oversight derived
  (not supplied outcome fields), `gammaRuleTransition`,
  `transition_wealth_invariant`. Wealth neither sufficient (1000 +
  self-amendment or captured oversight stays at V1) nor necessary
  (wealth 0 adopts V2 under valid procedure and bound).

## Earlier P9 / L8 / governance overlap (repo formal tree)

Searched `repo/formal/*.lean` 2026-12-19. Dispositions:

- L8: zero files mention the L8 designation. `L8Intervention` (1870) is
  a new object; nothing reused, renamed or dropped.
- P9: `ClaimConversionPower.PowerLevels` /
  `productive_not_institutional_NEGATIVE` (productive vs institutional
  vs constitutional power levels over supplied reals) and
  `GovernanceP9Coordinates.governance_p9_coordinates_PARTIAL` (supplied
  governance coordinates). Different ontology from counted converted
  stocks of named holders: bridge only (control over assets is not
  control over the system), not imported, not identified, not
  duplicated.
- Shares/weights: `OwnershipPowerAndInfluence.headline`,
  `InstitutionalPowerMeasure.institutionalPowerMeasure`,
  `PowerConcentration.ratio_step_eq`, `InstitutionalCaptureAndEntrenchment.headline`
  — ownership-share and supplied-weight dynamics. Bridge only; Phase I
  weights are sums of named institutional stocks on the common path.
- Governance/rule evolution: `EndogenousInstitutionalRuleEvolution.headline`
  (menu membership), `GovernanceFeedbackAndAmendment.menu_successor_valid`
  / `capped_decisive_amendment` (voting menu successor/decisiveness),
  `LedgerContestability.ledger_contestability` and tuple contestability
  coordinates. Different mechanisms (menus, votes, supplied coordinates)
  from a named rulebook moving through the Stage 1849 amendment
  procedure bounded by counted countervailing capacity: bridge only,
  not imported or identified. No duplicate stage created; the Phase I
  content not already present was exactly the conversion-to-influence
  weight, the L8 comparison, independence-gated oversight capacity and
  the bounded transition, each built once.
- Superseded index drafts batch1869-1876 (`RuleInfluence1869`,
  `InfluenceConcentration1870`, `InfluenceConversion1871`,
  `InfluenceCapture1872`): 0 keep as-is for every stage; topics were
  assigned from the condensed index, not the recovered plan. Untouched.

## Labels and residuals

All four stages PARTIAL; legitimacy OPEN (no legitimacy predicate
defined; procedure never presented as legitimacy). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
No repo edits, push, merge or publish.
