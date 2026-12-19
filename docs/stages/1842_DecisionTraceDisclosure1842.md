# Stage 1842 — Decision trace disclosure: reasons and evidence sufficient

Module: `DecisionTraceDisclosure1842.lean` (`formal/`, Phase D). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main with Phases B-J (1821-1880); no tag, release, publish or Zenodo. Existing drafts1837-1844 untouched, 0 keep
as-is; salvage only where documented below. Governing plan read in
full verbatim (`FULL_PLAN_1813_1880_RECOVERED.md`, Phase D table and
contestability text, Part VI four tests/five outcomes/one common path).
Base: Phase A Stages 1813-1820 decision-trace types
(`InstitutionalAccessControlCommon` through
`RecognitionGateFoundation1820`, integrated formal modules; compiled
against rebuild1813-1820 oleans, identical module names). Phases B/C
parallel, not yet available; no B/C types used.

## Plan spec vs built

- Plan: Require sufficient reasons and evidence for meaningful review. Missing in superseded drafts (remap), built new.
- Built: DisclosureSufficient over evidence actually examined (reasons, evidence identity, rule version, procedure, route+deadline); evaluate_disclosure_sufficient for arbitrary inputs; disclosure_imp_traceComplete bridge.
- Headline: evaluate_disclosure_sufficient; canonical_disclosure
- Witness (Test A): witness_1842: disclosure + well-formed appeal + timely filing on canonical path
- NEGATIVE (Test B, same model, one named hypothesis dropped): stripped_trace_NEGATIVE (same denied outcome, no reasons/evidence/route) and wrong_evidence_disclosure_NEGATIVE (evidence identity mismatch), same model
- Composition (Test C, exact module/theorem): Stage 1818 evaluate_trace_complete/TraceComplete; Stage 1841 evaluate_route_deadline; Stage 1837 canonicalAppeal.
- Hollow audit (Test D): Sufficiency pins evidence identity and route deadline beyond trace shape; stripped trace with identical outcome fails, so disclosure is not outcome restated.
- Remaining gaps: Disclosure to non-claimants, redaction, data boundaries are Phase B/E, not claimed.

## Semantic specification

1. Phenomenon: Claimant-facing disclosure of decision reasons and evidence relied upon. Title checked against content: module contains
   exactly the objects/results named above, no downstream phase material.
2. Ontologies and relation: InstitutionalAccessControl Phase A/D ontology,
   `UNVERSIONED — registry debt` (seed entry needed: institutional
   recognition/evidence/gate/appeal ontology; no registry identifier
   invented). Relation: composition (earlier Phase A/D theorems applied
   inside this stage, named in field 11); any bridge loss in field 13.
3. Context: none specified — abstract model. No institutional validity
   beyond the model's own rules; no claim about any real jurisdiction,
   institution or period may be drawn.
4. Definitions: operational-in-model definitions, constitutive inside the
   modelled rule system for appeal/decision status, stipulative as model
   of real appeal systems. Inherited load-bearing definitions cited to
   earlier stage notes, not reclassified. Name collisions: `AppealRoute`
   is the Stage 1818 trace route (superseded draft's local AppealRoute
   dropped); `Record`/`EvidenceRecord` are Phase A objects.
5. Results inventory: (a) evaluate_disclosure_sufficient; canonical_disclosure PROVED-in-model; (b) witness and
   NEGATIVE legs above. Stage PARTIAL.
6. Validity domain: Institutional: appeal/contestability semantics
   in-model. Epistemic: disclosure/correction legs concern evidence
   relied upon, not truth by recognition. Material: ClaimTrue legs reach
   the modelled world only where Stage 1813/1819 theorems are composed.
   Normative: rule legitimacy open, not established by correct review.
7. ROIE layers: Institutional layer; epistemic leg via evidence/
   disclosure; material/normative explicitly separate. Invariants
   satisfied by absence are disclosed as absence, not counted as passes.
8. Assumptions: Gate spec, rulebook, governance, bound values and
   canonical objects supplied/stipulated as documented. Supplied
   outcomes are not presented as derived; supplied-object legs keep the
   stage PARTIAL.
9. Witness: witness_1842: disclosure + well-formed appeal + timely filing on canonical path. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — stripped_trace_NEGATIVE (same denied outcome, no reasons/evidence/route) and wrong_evidence_disclosure_NEGATIVE (evidence identity mismatch), same model. Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert.
11. Composition and imports: Stage 1818 evaluate_trace_complete/TraceComplete; Stage 1841 evaluate_route_deadline; Stage 1837 canonicalAppeal. Method: manual proof-term reading
    at build time (2026-12-19) plus compile; imports are only the
    previous Phase D stage (1837 imports Phase A 1820).
12. Representational limitations: Full trace disclosed; no privacy/redaction model; reasons are named categories, not free text. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: Disclosure is claimant-facing projection of Stage 1818 trace, bridged by disclosure_imp_traceComplete, not a second trace type.
14. Revision procedure (in-model): Disclosure enables factual ground to identify what to correct (1838) and is a leg of 1843.
15. Revision procedure (research): module definitions may be revised by
    the programme owner under ROIE Sections 7.2/9.7/11 with downstream
    re-audit of importing stages 1837-1844 and the four tests re-run;
    decision record: Phase D rebuild follows the recovered governing
    plan over the superseded index-based drafts (remap verdict 0 keep),
    reversal criterion is a governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an
    adopting institution's actual appeal records showing the named
    separations; revision trigger is evidence that a stage distinction
    cannot represent a real appeal state. No falsifier/competitor is
    invented for definitionally-true in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1842 topic replaced by recovered-plan Phase D
    objective for stage 1842 (governing plan + REMAP_1837_1852.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-19.
