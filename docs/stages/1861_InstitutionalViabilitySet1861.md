# Stage 1861 — institutional viability set K_I

Module: `InstitutionalViabilitySet1861.lean` (`formal/`, Phase G). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main with Phases B-J (1821-1880); no tag, release, publish or Zenodo. Governing plan read verbatim:
`~/workspace/proactivity/FULL_PLAN_1813_1880_RECOVERED.md`, Phase G
(Stages 1861-1864) plus Part VI method (four tests, honest labels,
single common path). Author: Shehzad Ahmed.

## Plan spec vs built

- Plan: Define the institutional safe set K_I = K_evidence ∩ K_authority ∩ K_appeal ∩ K_revision ∩ K_access, preserving evidence integrity/provenance, valid rule versions, independent review, accessible appeal, legitimate amendment, administrative resources B_t^I ≥ C_verification+C_audit+C_appeal+C_maintenance, and required alternative pathways.
- Built: InstitutionalState (data only, no proof fields), five component sets as conjunctions of named earlier-phase legs, InstitutionalViability intersection, canonicalInstitutionalState X₀, canonical_institutional_viability : X₀ ∈ K_I.
- Headline: canonical_institutional_viability
- Witness (Test A): witness_1861: X₀∈K_I with budget inequality, gamma=1/3 and ChecksAndBalances explicit
- NEGATIVE (Test B, same model, named hypothesis dropped): viability_leg_drop_NEGATIVE: budget cut, captured governance, and facility withdrawal each move the identical canonical state out of K_I through a different leg
- Composition (Test C, exact module/theorem): 1814 witness_1814; 1815 admissibility_rule_dependent; 1835 alternativePathResilience1835_PARTIAL; 1836 witness_1836; 1843 canonical_meaningful_appeal; 1845 canonical_matrix_coverage/canonical_no_unchecked_holder; 1846 canonical_separation; 1847 canonical_independent_verification; 1848 canonical_archive_preservation; 1849 canonical_amendment_procedure; 1850 canonical_interoperability; 1851 witness_1851/canonical_concentration; 1852 canonical_checks_and_balances
- Hollow audit (Test D): viability_not_state_field_hollow: identical components, budget-only or governance-only change leaves K_I
- Remaining gaps: Safe set defined and inhabited in-model only; preservation 1862, main theorem 1863; Phase F feedback not internalised in K_I (composed at 1864); legitimacy/material/epistemic validity open.

## Semantic specification

1. Phenomenon: institutional viability set K_I. Title checked against content: module contains
   exactly the objects/results named above, no downstream phase material
   beyond the documented composition.
2. Ontologies and relation: InstitutionalAccessControl Phase A-G ontology,
   `UNVERSIONED — registry debt` (seed entry needed: institutional
   recognition/evidence/gate/network/authority/viability ontology; no
   registry identifier invented). Relation: composition (earlier-phase
   theorems applied inside this stage, named in field 11); bridge loss
   in field 13.
3. Context: none specified — abstract model. No institutional validity
   beyond the model's own rules; no claim about any real jurisdiction,
   institution or period may be drawn.
4. Definitions: viability/policy/trajectory definitions are
   operational-in-model and constitutive inside the modelled rule system
   for safe-set membership and preservation status, stipulative as a
   model of real institutional viability. The state carries data only,
   no proof or conclusion fields; policy existence is exhibited as the
   explicit maintenance policy and derived by induction, never supplied.
5. Results inventory: headline and four-test theorems listed above,
   PROVED-in-model; stage label PARTIAL. Safe set defined and inhabited in-model only; preservation 1862, main theorem 1863; Phase F feedback not internalised in K_I (composed at 1864); legitimacy/material/epistemic validity open.
6. Validity domain: Institutional: viability/contestability semantics
   in-model. Epistemic: approval rests on admissible evidence (1815/1818),
   not truth (1814 limit stands). Material: not established. Normative:
   amendment/rule legitimacy OPEN (1819/1849). The four validities are
   not collapsed.
7. ROIE layers: Institutional layer; epistemic leg via admissibility and
   provenance; material/normative explicitly separate. Invariants
   satisfied by absence are disclosed as absence, not counted as passes.
8. Assumptions: Safe set defined and inhabited in-model only; preservation 1862, main theorem 1863; Phase F feedback not internalised in K_I (composed at 1864); legitimacy/material/epistemic validity open. Supplied topology, rules, costs, governance
   and restoration capacities are primitives specifying routes, rules and
   action effects, not outcomes; gate outcomes are computed by Stage 1818
   `evaluate` inside the outcome assignments, not supplied as bare
   outcomes. Disturbances are restricted to the eight named values.
9. Witness: witness_1861: X₀∈K_I with budget inequality, gamma=1/3 and ChecksAndBalances explicit. Canonical path is a single
   actor/asset/claim/evidence family by design (common-path requirement,
   plan Part VI.3); heterogeneity across households/sectors is not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — viability_leg_drop_NEGATIVE: budget cut, captured governance, and facility withdrawal each move the identical canonical state out of K_I through a different leg. Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert. Budget, costs,
    governance, facilities, evidence dates and action flags are each
    shown load-bearing by a NEGATIVE or boundary case in 1861-1864.
11. Composition and imports: 1814 witness_1814; 1815 admissibility_rule_dependent; 1835 alternativePathResilience1835_PARTIAL; 1836 witness_1836; 1843 canonical_meaningful_appeal; 1845 canonical_matrix_coverage/canonical_no_unchecked_holder; 1846 canonical_separation; 1847 canonical_independent_verification; 1848 canonical_archive_preservation; 1849 canonical_amendment_procedure; 1850 canonical_interoperability; 1851 witness_1851/canonical_concentration; 1852 canonical_checks_and_balances. Method: manual proof-term
    reading at build time (2026-12-19) plus compile; imports are only
    the previous Phase G stage (hence Phases A-E lineage) and, at 1864,
    Phase F `ModulationFeedbackProperties1860`, actually used.
12. Representational limitations: One actor/claim/evidence family and one
    canonical network by common-path design; no heterogeneity, population,
    fiscal-revenue or equilibrium claim. Excluded attributes are borne by
    affected parties in any real adoption; this abstract model represents
    none of them. Appeal cycle and amendment proposal are carried across
    periods (capacity preserved; adoption/renewal dynamics open).
13. Translation and loss audit: earlier viability/kernel modules
    (OWRV viability kernel, Shehzad Equation V-infinity, LedgerContestability
    door total, ContestabilityKernel scalar) are different ontologies, not
    imported and not identified with K_I; no identification claimed.
    Superseded index-based drafts untouched, 0 keep as-is.
14. Revision procedure (in-model): appeal, correction, independent review
    and procedurally valid amendment are legs of K_I itself; whether the
    amended rule is legitimate remains OPEN (1849).
15. Revision procedure (research): module definitions may be revised by
    the programme owner under ROIE Sections 7.2/9.7/11 with downstream
    re-audit of importing stages and the four tests re-run; decision
    record: Phase G rebuild follows the recovered governing plan over the
    superseded index-based drafts (remap 0 keep), reversal criterion is a
    governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an
    adopting institution's actual gate topology, decision traces, appeal
    records, authority assignments, administrative budgets and disturbance
    history showing the named separations and capacities; revision trigger
    is evidence that a stage distinction cannot represent a real pathway,
    appeal or revision state. No falsifier/competitor is invented for
    definitionally-true in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1861 topic replaced by recovered-plan Phase G
    objective for stage 1861 (governing plan + remap); label PARTIAL
    retained, no label upgrade. Baseline 2026-12-19.
