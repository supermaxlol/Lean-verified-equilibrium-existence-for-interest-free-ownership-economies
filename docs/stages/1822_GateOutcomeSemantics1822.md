# Stage 1822 — GateOutcomeSemantics1822

Module: `GateOutcomeSemantics1822.lean` (`formal/`, Phase B). Label: **PARTIAL**
(in-model legs proved; gaps in fields 5/8/12). Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main with Phases B-J (1821-1880); no tag, release, publish or Zenodo.
Superseded batch1821-1828 drafts untouched; salvage only as documented
(remap KEEP 0/8, REBUILD 3, MISSING 5).

## Plan spec vs built

- Plan (FULL_PLAN_1813_1880_RECOVERED.md, Phase B): Prove distinct semantics for approval, denial, pending and conditional decisions (+referred, five outcomes).
- Cross-cutting: pipeline event→observation→record→evidence→admissibility→recognition→rights→authorization→action→settlement not collapsed; five outcomes approved/denied/conditional/pending/referred; four tests; one common institutional path (farmer/registry/bank/herd/herdClaim/canonicalEvidence); honest PARTIAL/OPEN.
- Built: GrantsAccess/FinalDenial/AwaitsCondition/AwaitsVerification/ReferredElsewhere partition outcomes; scope mismatch refers with reason, unverified pends with reason; all five exhibited.
- Headline: outcome_semantics_partition; evaluate_branch_semantics
- Witness (Test A): witness_1822: five outcomes in semantic classes with distinct next steps
- NEGATIVE (Test B, same model, one named hypothesis dropped): outcome_collapse_NEGATIVE (five-outcome distinction dropped: Boolean collapse identifies conditional/pending/referred with denied)
- Composition (Test C, exact module/theorem): 1818 witness_1818/non_denial_outcomes_distinct/boolean_collapse_NEGATIVE/nextStep/collapseOutcome. Salvage: none; superseded 1822 composition renames to 1828 core.
- Hollow audit (Test D): Semantics stipulated per constructor (disclosed) but branch theorems tie outcomes+reasons to evaluate inputs; witness exhibits through evaluate, not hand-written decisions.
- Remaining gaps: Obligations of other institutions under conditional/pending/referred: Phases C-D.

## Semantic specification

1. Phenomenon: Prove distinct semantics for approval, denial, pending and conditional decisions (+referred, five outcomes). Title checked against content: module contains exactly the objects/results above, no downstream phase material.
2. Ontologies and relation: InstitutionalAccessControl Phase A/B ontology, `UNVERSIONED — registry debt` (seed entry needed: institutional recognition/evidence/gate/classification ontology; no registry identifier invented). Relation: composition (earlier Phase A/B theorems applied inside this stage, named in field 11).
3. Context: none specified — abstract model. No institutional validity beyond the model's own rules; no claim about any real jurisdiction, institution or period may be drawn.
4. Definitions: load-bearing definitions in Built above; operational-in-model decision/classification procedures, constitutive inside the modelled rule system for status outcomes, stipulative as a model of real institutions; type inside model vs under adoption recorded separately. Inherited definitions cited to earlier stage notes, not reclassified. Name collisions: `Event` vs `EscPrimitives.Event` (bridge `toEscEvent`, no identification theorem, Phase A field 4).
5. Results inventory: (a) headline outcome_semantics_partition; evaluate_branch_semantics PROVED-in-model; (b) witness theorem; (c) NEGATIVE boundary theorem. Stage PARTIAL; legitimacy OPEN where applicable (1826 explicitly).
6. Validity domain: Institutional: gate/classification semantics in-model. Epistemic: decisions rest on admissible/projected evidence, not truth. Material: not established. Normative: rule/target legitimacy open. Non-collapse per entry.
7. ROIE layers: Institutional and epistemic legs; material/normative explicitly separate and not covered. Invariants satisfied by absence disclosed as absence, not passes.
8. Assumptions: gate specs, rulebooks/criteria, facilities, actor data and access policy supplied/stipulated as named; supplied outcomes never presented as derived; supplied-object legs keep stage PARTIAL. Missing derivations: Obligations of other institutions under conditional/pending/referred: Phases C-D.
9. Witness: witness_1822: five outcomes in semantic classes with distinct next steps. Statement exhibits listed legs; proof term applies composition theorems in field 11. Single canonical actor/asset/event family by design (common-path requirement); household/sector heterogeneity not claimed for this institutional leg.
10. NEGATIVEs: (a) dropped-hypothesis — outcome_collapse_NEGATIVE (five-outcome distinction dropped: Boolean collapse identifies conditional/pending/referred with denied). Inert fields and translation loss recorded in fields 12/13 where they apply; no declared field silently inert.
11. Composition and imports: 1818 witness_1818/non_denial_outcomes_distinct/boolean_collapse_NEGATIVE/nextStep/collapseOutcome. Salvage: none; superseded 1822 composition renames to 1828 core. Method: manual proof-term reading at build time (2026-12-19) plus compile; import is only previous Phase B stage (linear chain over Phase A 1820).
12. Representational limitations: Obligations of other institutions under conditional/pending/referred: Phases C-D. Excluded attributes borne by affected parties in any real adoption; this abstract model represents none of them.
13. Translation and loss audit: No new translation; relation to ESC base via Phase A admissibility/recognition legs only (1815 partial translation, debt recorded). No ledger entry claimed.
14. Revision procedure (in-model): appeal route in every Stage 1818 trace; meaningful review/reversal is Phase D, not established here. Rule-version change modelled in 1825; adoption legitimacy Phase E/I.
15. Revision procedure (research): definitions revisable by programme owner under ROIE Sections 7.2/9.7/11 with downstream re-audit of importing stages and four tests re-run; decision record: Phase B rebuild follows recovered governing plan over superseded index drafts (remap 0 keep); reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an adopting institution's actual pipeline records showing the named separations; revision trigger is evidence a stage distinction cannot represent a real decision/classification state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded index-based stage 1822 topic replaced by recovered-plan Phase B objective (governing plan + batch1821-1828/REMAP_1821_1828.md); label PARTIAL retained, no upgrade. Baseline 2026-12-19.
