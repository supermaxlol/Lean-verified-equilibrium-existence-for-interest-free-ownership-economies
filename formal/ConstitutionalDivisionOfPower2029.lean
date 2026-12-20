/-
Copyright (c) 2026 Shehzad Ahmed. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Shehzad Ahmed
-/
import IndependentAuditAndVerificationCapacity2028

/-!
# Constitutional division of power (Stage 2029, Wave IX)

Plan: divided powers, checks, vetoes and amendment procedures.
Division here is the conjunction the earlier waves earned, not
a new constitution type: formal separation (1990), substantive
independence (1990), veto assent actually given (1991), checks
and balances with meaningful appeal (1852), and a valid
amendment procedure by a non-operator (1986, through 1992).
L8 seven questions in `divisionAudit`.

Overlap audit (exact): reuses Stage 1992
`institutionalPowerCapstone1992_PARTIAL` legs (amendment,
separation, substantive independence, veto, Stage 1984
headline conjunct);
Stage 1852 `ChecksAndBalances`, `canonical_checks_and_balances`;
Stage 1991 `DecisionPasses`; Stage 1845/1846 matrix/separation
through 1990. `DivisionOfPower` is new only as the named
conjunction over supplied governance/matrix/channels/assent.
Amendment legitimacy remains OPEN since Stage 1849; a valid
procedure is not a legitimate amendment (ROIE non-collapse).

**Status: PARTIAL (conditional).** Conjunction proved in-model;
constitutional legitimacy, entrenchment and real veto politics
OPEN. Counts 0/2/10 unchanged. Merged to main; not a tagged release.
-/

namespace CountervailingPower

open InstitutionalAccessControl SocialTemporalPower
  InstitutionalPower PowerArchitecture EpistemicPower

/-- Divided power over a governance structure, authority matrix,
dependence channels and veto assent list. -/
def DivisionOfPower (gov : Governance) (m : AuthorityMatrix)
    (dep : DependenceChannels) (assent : List Institution) : Prop :=
  FormallySeparated m ∧
    SubstantivelyIndependent dep gov verifierInst registry ∧
    DecisionPasses [auditorInst, ruleAuthority] assent ∧
    ChecksAndBalances gov m archiveV1 archiveV2

/-- L8 audit: constrains constitutional rule-making power, bank
loses unilateral rule influence, rule authority/auditor check
gains, no shift, no new bottleneck, capturable, challengeable. -/
def divisionAudit : InterventionAudit :=
  ⟨PowerDomain.constitutionalRulemaking, bank, ruleAuthority,
    true, none, false, true, true⟩

/-- Division implies formal separation, generally -- and the
converse is the NEGATIVE below, not a theorem. -/
theorem division_imp_formal {gov : Governance}
    {m : AuthorityMatrix} {dep : DependenceChannels}
    {assent : List Institution}
    (h : DivisionOfPower gov m dep assent) :
    FormallySeparated m := h.1

/-- Canonical check (witness check, not the headline;
PARTIAL as a stage, proved in-model): division of
power canonical, valid amendment procedure (1992 leg), L8 audit
passes, effective-audit leg composed. -/
theorem constitutionalDivisionOfPower2029_canonical_check_PARTIAL :
    DivisionOfPower canonicalGovernance canonicalMatrix
        selfDependence [auditorInst, ruleAuthority] ∧
      ValidAmendmentProcedure canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 canonicalAmendment ∧
      L8AuditPasses divisionAudit ∧
      EffectiveAudit canonicalAudit :=
  ⟨⟨institutionalPowerCapstone1992_PARTIAL.2.2.2.2.2.1,
      institutionalPowerCapstone1992_PARTIAL.2.2.2.2.2.2.1,
      institutionalPowerCapstone1992_PARTIAL.2.2.2.2.2.2.2.1,
      canonical_checks_and_balances.1⟩,
    institutionalPowerCapstone1992_PARTIAL.2.1, by decide,
    independentAuditAndVerificationCapacity2028_canonical_check_PARTIAL.1⟩

/-- Witness (Test A): headline applied -- amendment valid,
checks and balances stand, division domain named. -/
theorem witness_2029 :
    DivisionOfPower canonicalGovernance canonicalMatrix
        selfDependence [auditorInst, ruleAuthority] ∧
      ChecksAndBalances canonicalGovernance canonicalMatrix
        archiveV1 archiveV2 ∧
      divisionAudit.constrained =
        PowerDomain.constitutionalRulemaking :=
  ⟨constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1,
    canonical_checks_and_balances.1, rfl⟩

/-- NEGATIVE (Test B, dropped hypotheses named): withheld veto
assent breaks division; common dependence breaks it while
formal separation stands (1990/1992) -- divided names are not
divided power, and the division itself can be captured through
shared channels (Part VII). -/
theorem division_leg_drop_NEGATIVE :
    ¬ DivisionOfPower canonicalGovernance canonicalMatrix
        selfDependence [auditorInst] ∧
      ¬ DivisionOfPower canonicalGovernance canonicalMatrix
          commonDependence [auditorInst, ruleAuthority] ∧
      FormallySeparated canonicalMatrix :=
  ⟨(by
      intro h
      exact institutionalDependenceAndVeto1991_PARTIAL.2.1 h.2.2.1),
    (by
      intro h
      exact formal_not_substantive_NEGATIVE.2.2.1 h.2.1),
    formal_not_substantive_NEGATIVE.1⟩

/-- Hollow audit (Test D): same matrix/governance flips with
assent alone and with dependence channels alone. -/
theorem division_not_supplied_hollow :
    DivisionOfPower canonicalGovernance canonicalMatrix
        selfDependence [auditorInst, ruleAuthority] ∧
      ¬ DivisionOfPower canonicalGovernance canonicalMatrix
          selfDependence [auditorInst] ∧
      ¬ DivisionOfPower canonicalGovernance canonicalMatrix
          commonDependence [auditorInst, ruleAuthority] :=
  ⟨constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1,
    division_leg_drop_NEGATIVE.1,
    division_leg_drop_NEGATIVE.2.1⟩

/-- General headline (Stage 2029, true generalisation,
PARTIAL): for ANY governance structure, authority matrix,
dependence channels, veto assent list and extra assenting
institution, and ANY archive pair and amendment proposal,
under the named conditions of formal separation
(`hformal`, Stage 1990), substantive independence of
verifier from registry (`hindep`, Stage 1990), veto assent
actually given (`hveto`, Stage 1991), checks and balances
(`hchecks`, Stage 1852) and a valid amendment procedure
(`hamend`, Stage 1849), power is divided -- and stays
divided when the extra institution also assents (Stage
1991 `decisionPasses_mono` composed in the proof) -- the
verifier/registry pair is nominally separated (Stage 1990
`substantive_imp_nominal` composed), and the amendment
extends the archive append-only under a reviewer
independent of its proposer. The closed canonical
conjunction is retained only as the witness check
`constitutionalDivisionOfPower2029_canonical_check_PARTIAL`.
PARTIAL: constitutional legitimacy, entrenchment and real
veto politics remain OPEN; a valid procedure is not a
legitimate amendment. -/
theorem constitutionalDivisionOfPower2029_PARTIAL
    (gov : Governance) (m : AuthorityMatrix)
    (dep : DependenceChannels) (assent : List Institution)
    (extra : Institution)
    (archiveBefore archiveAfter : RuleArchive)
    (amendment : AmendmentProposal)
    (hformal : FormallySeparated m)
    (hindep : SubstantivelyIndependent dep gov verifierInst
      registry)
    (hveto : DecisionPasses [auditorInst, ruleAuthority]
      assent)
    (hchecks : ChecksAndBalances gov m archiveV1 archiveV2)
    (hamend : ValidAmendmentProcedure gov m archiveBefore
      archiveAfter amendment) :
    DivisionOfPower gov m dep (extra :: assent) ∧
      DecisionPasses [auditorInst, ruleAuthority]
        (extra :: assent) ∧
      NominallySeparated verifierInst registry ∧
      ValidAmendmentProcedure gov m archiveBefore
        archiveAfter amendment ∧
      archiveAfter =
        archiveBefore ++ [amendment.newRulebook] ∧
      IndependentOf gov amendment.reviewer
        amendment.proposer := by
  have hpass : DecisionPasses [auditorInst, ruleAuthority]
      (extra :: assent) :=
    decisionPasses_mono
      (by
        intro v hv
        exact List.mem_cons_of_mem extra hv)
      hveto
  exact ⟨⟨hformal, hindep, hpass, hchecks⟩, hpass,
    substantive_imp_nominal hindep, hamend,
    hamend.2.2.2.2.2.2.2.2, hamend.2.2.2.1⟩

/-- Witness (Test A): canonical governance, matrix,
self-dependence and joint veto assent, the bank assenting
in addition, canonical archives and amendment; every
headline hypothesis holds and the headline is applied. -/
theorem constitutionalDivisionOfPower2029_PARTIAL_witness :
    ∃ (gov : Governance) (m : AuthorityMatrix)
      (dep : DependenceChannels) (assent : List Institution)
      (extra : Institution)
      (archiveBefore archiveAfter : RuleArchive)
      (amendment : AmendmentProposal),
      FormallySeparated m ∧
        SubstantivelyIndependent dep gov verifierInst
          registry ∧
        DecisionPasses [auditorInst, ruleAuthority] assent ∧
        ChecksAndBalances gov m archiveV1 archiveV2 ∧
        ValidAmendmentProcedure gov m archiveBefore
          archiveAfter amendment ∧
        (DivisionOfPower gov m dep (extra :: assent) ∧
          DecisionPasses [auditorInst, ruleAuthority]
            (extra :: assent) ∧
          NominallySeparated verifierInst registry ∧
          ValidAmendmentProcedure gov m archiveBefore
            archiveAfter amendment ∧
          archiveAfter =
            archiveBefore ++ [amendment.newRulebook] ∧
          IndependentOf gov amendment.reviewer
            amendment.proposer) :=
  ⟨canonicalGovernance, canonicalMatrix, selfDependence,
    [auditorInst, ruleAuthority], bank, archiveV1, archiveV2,
    canonicalAmendment,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.1,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.1,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.2.1,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.2.2,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.2.1,
    constitutionalDivisionOfPower2029_PARTIAL
      canonicalGovernance canonicalMatrix selfDependence
      [auditorInst, ruleAuthority] bank archiveV1 archiveV2
      canonicalAmendment
      constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.1
      constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.1
      constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.2.1
      constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.2.2
      constitutionalDivisionOfPower2029_canonical_check_PARTIAL.2.1⟩

/-- NEGATIVE (Test B, dropped hypothesis: veto assent,
`hveto`). Same model: formal separation, substantive
independence, checks and balances and the valid amendment
procedure all hold, but with the rule authority's assent
withheld the decision does not pass -- the bank's extra
assent does not substitute -- and power is not divided.
Assent by non-veto holders is not division. -/
theorem constitutionalDivisionOfPower2029_general_NEGATIVE :
    FormallySeparated canonicalMatrix ∧
      SubstantivelyIndependent selfDependence
          canonicalGovernance verifierInst registry ∧
      ¬ DecisionPasses [auditorInst, ruleAuthority]
          [auditorInst] ∧
      ChecksAndBalances canonicalGovernance canonicalMatrix
          archiveV1 archiveV2 ∧
      ValidAmendmentProcedure canonicalGovernance
          canonicalMatrix archiveV1 archiveV2
          canonicalAmendment ∧
      ¬ DivisionOfPower canonicalGovernance canonicalMatrix
          selfDependence (bank :: [auditorInst]) :=
  ⟨constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.1,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.1,
    institutionalDependenceAndVeto1991_PARTIAL.2.1,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.1.2.2.2,
    constitutionalDivisionOfPower2029_canonical_check_PARTIAL.2.1,
    by
      intro h
      have hmem := h.2.2.1 ruleAuthority (by decide)
      exact absurd hmem (by decide)⟩

end CountervailingPower

#print axioms CountervailingPower.division_imp_formal
#print axioms CountervailingPower.constitutionalDivisionOfPower2029_canonical_check_PARTIAL
#print axioms CountervailingPower.witness_2029
#print axioms CountervailingPower.division_leg_drop_NEGATIVE
#print axioms CountervailingPower.division_not_supplied_hollow
#print axioms CountervailingPower.constitutionalDivisionOfPower2029_PARTIAL
#print axioms CountervailingPower.constitutionalDivisionOfPower2029_PARTIAL_witness
#print axioms CountervailingPower.constitutionalDivisionOfPower2029_general_NEGATIVE
