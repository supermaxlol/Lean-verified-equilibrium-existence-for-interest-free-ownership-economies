# Stage 1829 — directed typed graph of institutions and access routes

Module: `GateNetwork1829.lean` (`formal/`, Phase C). Label: **PARTIAL**
(in-model legs proved; stage PARTIAL for reasons in field 5/8).
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main with Phases B-J (1821-1880); no tag, release, publish or Zenodo. Superseded index-based batch1829-1836
untouched; salvage only where documented below (remap verdict 0 keep
as-is). Governing plan read verbatim:
`~/workspace/proactivity/FULL_PLAN_1813_1880_RECOVERED.md`, Phase C.

## Plan spec vs built

- Plan: Represent institutions and access relationships as a directed typed graph.
- Built: EdgeKind (sequential/alternative/conditional/referral/appeal), NodeRole, GateNetwork (typed edge, roleOf, gateOf GateSpec), NetReach, removeNode, Separates; canonical network entry-registration-three alternative verifiers-recognition-insurance-financing registration-market access plus conditional/referral/appeal edges; canonicalOutcome computed by Stage 1818 evaluate on common-path evidence variants.
- Headline: gateNetwork1829_PARTIAL; canonical_outcome_profile; netReach_trans/mono/preserves; bypass_not_separates
- Witness (Test A): witness_1829: route entry to market, verifier layer pending/approved/denied, financing conditional
- NEGATIVE (Test B, same model, one named hypothesis dropped): untyped_collapse_NEGATIVE (collapsing edge kinds identifies alternative with sequential although no sequential edge 1 to 3 exists)
- Composition (Test C, exact module/theorem): Stage 1818 GateSpec/GateOutcome/evaluate/evaluate_trace_complete; canonical_institutions_distinct; Stage 1820 lineage by import. Salvage: Reach/removeNode/Separates/bypass substrate of superseded RoieNetworkTypes1829 rebuilt typed; duplicate evidence/claim/validity types dropped.
- Hollow audit (Test D): network_not_outcome_hollow: same network/route, conditional vs approved financing outcome
- Remaining gaps: Topology, roles, rulebooks supplied; no real institution represented; Phase B semantics compose via outcome assignment.

## Semantic specification

1. Phenomenon: directed typed graph of institutions and access routes. Title checked against content: module contains
   exactly the objects/results named above, no downstream phase material.
2. Ontologies and relation: InstitutionalAccessControl Phase A/C ontology,
   `UNVERSIONED — registry debt` (seed entry needed: institutional
   recognition/evidence/gate/network ontology; no registry identifier
   invented). Relation: composition (Phase A and earlier Phase C theorems
   applied inside this stage, named in field 11); bridge loss in field 13.
3. Context: none specified — abstract model. No institutional validity
   beyond the model's own rules; no claim about any real jurisdiction,
   institution or period may be drawn.
4. Definitions: network/access definitions are operational-in-model and
   constitutive inside the modelled rule system for route/eligibility
   status, stipulative as a model of real gate networks. Gate outcomes
   are Phase A `GateOutcome` from Stage 1818 `evaluate`, not a new type,
   so Phase B semantics compose by supplying the assignment. Name
   collisions: `NetReach` here vs Stage 1816 pipeline `Reach` and Stage
   1063 list-state reachability — distinct relations, no identification.
5. Results inventory: headline and four-test theorems listed above,
   PROVED-in-model; stage label PARTIAL. Topology, roles, rulebooks supplied; no real institution represented; Phase B semantics compose via outcome assignment.
6. Validity domain: Institutional: route/eligibility semantics in-model.
   Epistemic: gate approval rests on admissible evidence (Stage 1818),
   not truth. Material: not established. Normative: rule legitimacy open.
   The four validities are not collapsed.
7. ROIE layers: Institutional layer; epistemic leg via admissibility;
   material/normative explicitly separate. Invariants satisfied by
   absence are disclosed as absence, not counted as passes.
8. Assumptions: Topology, roles, rulebooks supplied; no real institution represented; Phase B semantics compose via outcome assignment. Supplied topology/rules/requirements are
   primitives specifying routes and rules, not outcomes; canonical
   outcomes are computed by `evaluate`, not supplied as bare outcomes.
9. Witness: witness_1829: route entry to market, verifier layer pending/approved/denied, financing conditional. Canonical path is a single actor/asset/claim/
   evidence family by design (common-path requirement, plan Part VI.3);
   heterogeneity across households/sectors is not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — untyped_collapse_NEGATIVE (collapsing edge kinds identifies alternative with sequential although no sequential edge 1 to 3 exists). Kinds (d)
    inert-parameter and (e) translation-loss recorded in fields 12/13
    where they apply; no declared field is silently inert.
11. Composition and imports: Stage 1818 GateSpec/GateOutcome/evaluate/evaluate_trace_complete; canonical_institutions_distinct; Stage 1820 lineage by import. Salvage: Reach/removeNode/Separates/bypass substrate of superseded RoieNetworkTypes1829 rebuilt typed; duplicate evidence/claim/validity types dropped. Method: manual proof-term reading
    at build time (2026-12-19) plus compile; imports are only the
    previous Phase C stage (hence Phase A lineage) actually used.
12. Representational limitations: Single canonical network; entry/destination/appeal nodes carry no-gate approved convention distinguished by gateOf/roleOf; appeal route typed only, Phase D semantics absent. Excluded attributes are
    borne by affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: superseded batch substrate salvaged only
    as documented in field 11; duplicate types and off-plan topics
    dropped to their plan homes per REMAP_1829_1836.md, not translated.
    Earlier scalar/network modules (LedgerContestability door total,
    NetworkResilience production routes, CaptureConcentration shares)
    are different ontologies, not imported; no identification claimed.
14. Revision procedure (in-model): appeal route is typed in the network
    and present in decision traces; whether review can reverse is
    Phase D — presence here does not establish meaningful appeal.
15. Revision procedure (research): module definitions may be revised by
    the programme owner under ROIE Sections 7.2/9.7/11 with downstream
    re-audit of importing stages and the four tests re-run; decision
    record: Phase C rebuild follows the recovered governing plan over
    the superseded index-based drafts (remap 0 keep), reversal criterion
    is a governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an
    adopting institution's actual gate topology, decision traces and
    route/eligibility records showing the named separations; revision
    trigger is evidence that a stage distinction cannot represent a real
    pathway state. No falsifier/competitor is invented for
    definitionally-true in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1829 topic replaced by recovered-plan Phase C
    objective for stage 1829 (governing plan + REMAP_1829_1836.md);
    label PARTIAL retained, no label upgrade. Baseline 2026-12-19.
