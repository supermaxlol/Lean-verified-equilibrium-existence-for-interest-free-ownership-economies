# Stage 1841 — Appeal timeliness: bounded review periods

Module: `AppealTimeliness1841.lean` (`formal/`, Phase D). Label: **PARTIAL**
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

- Plan: Define bounded review periods and procedural timeliness.
- Built: TimelyFiling (by issued route deadline), BoundedReview (decision within bound after filing), TimelyAppeal conjunction; evaluate_route_deadline (deadline = decision+30 for all evaluate decisions); timely_mono_bound.
- Headline: canonicalAppeal_timely; evaluate_route_deadline
- Witness (Test A): witness_1841: well-formed, timely (filed 12, review 20, bound 30), reversal available
- NEGATIVE (Test B, same model, one named hypothesis dropped): late_filing_NEGATIVE (filed 41 > deadline 40) and unbounded_review_NEGATIVE (review at 1012 vs bound 30), same model
- Composition (Test C, exact module/theorem): Stage 1837 canonicalAppeal; Stage 1818 evaluate route. Salvage: filing window from superseded window/finality draft; bounded review duration added (remap gap).
- Hollow audit (Test D): Deadline is proved a property of evaluate for arbitrary inputs, not stipulated per appeal; both bounds separately falsifiable.
- Remaining gaps: Bound values stipulated model parameters; consequences of reviewer delay beyond untimeliness not modelled.

## Semantic specification

1. Phenomenon: Filing window and bounded review period for appeals. Title checked against content: module contains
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
5. Results inventory: (a) canonicalAppeal_timely; evaluate_route_deadline PROVED-in-model; (b) witness and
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
9. Witness: witness_1841: well-formed, timely (filed 12, review 20, bound 30), reversal available. Statement exhibits the legs listed; proof term
   applies the composition theorems in field 11. Canonical path is a
   single actor/asset/event family by design (common-path requirement);
   heterogeneity across households/sectors is not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — late_filing_NEGATIVE (filed 41 > deadline 40) and unbounded_review_NEGATIVE (review at 1012 vs bound 30), same model. Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert.
11. Composition and imports: Stage 1837 canonicalAppeal; Stage 1818 evaluate route. Salvage: filing window from superseded window/finality draft; bounded review duration added (remap gap). Method: manual proof-term reading
    at build time (2026-12-19) plus compile; imports are only the
    previous Phase D stage (1837 imports Phase A 1820).
12. Representational limitations: Discrete periods; no tolling, extension, or capacity queueing. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: Finality here is untimeliness after deadline, not identified with Stage 1068/1219/1234 finality locks; see overlap audit.
14. Revision procedure (in-model): Timeliness is one leg of meaningful appeal (1843); late review breaks it.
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
    index-based stage 1841 topic replaced by recovered-plan Phase D
    objective for stage 1841 (governing plan + REMAP_1837_1852.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-19.
