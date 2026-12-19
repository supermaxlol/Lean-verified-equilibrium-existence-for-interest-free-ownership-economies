# Stage 1929 — AIDataSourceProvenance1929

Module: `AIDataSourceProvenance1929.lean` (rebuild1929-1936, Wave VII). Label: **PARTIAL**
(conditional; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge, CI or publish. Plan read full verbatim
(FULL_PLAN_1881_1960_RECOVERED.md Wave VII table, critical decomposition
table, Theorem D, tests table, failure mode 5, milestone E): item
confirmed against task steer (provenance/snapshot/retrieval/tool/claim
graph/citation support/contradiction abstention/capstone Theorem D).

## Plan spec vs built

- Plan: Record where each input or retrieved item originated.
- Cross-cutting: four tests; one canonical path across 1929-1936
  (source A states executed output 5, source B states correct answer 6,
  snapshot v1, trace query 42, tool 3/57->5/nonce 77, claim 1 states 5);
  honest PARTIAL conditional (identity commitment interface, stated-value
  support in-model); computation/integrity verification never presented
  as truth verification.
- Built: SourceItem (doc/passage/stated value/origin/authenticated) committed via 1890; A states 5, B states 6, both authenticated; 1885 ProvenanceBound and provenance-not-truth composed exactly.
- Headline: aiDataSourceProvenance1929_PARTIAL
- Witness (Test A): witness_1929: A=executed 5, B=correct 6, distinct commitments.
- NEGATIVE (Test B, same model, named leg dropped): source_authentication_drop_NEGATIVE: unauthenticated copy opens own commitment; 1885 unauthenticated history fails binding only via that leg.
- Composition (Test C, exact module/theorem): 1928 capstone chain (hence 1921-1927, 1893/1890) + 1885 claimProvenanceBinding1885_PARTIAL.1, provenance_not_truth_hollow.
- Hollow audit (Test D): source_not_supplied_hollow: passage/authentication flips commitment. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Remaining gaps: origin really observed stated value, source reliability, hiding commitment OPEN.

## Semantic specification

1. Phenomenon: Record where each input or retrieved item originated. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: VerifiableAI Wave VII ontology joining
   Wave VI execution (1921-1928) and Wave I provenance (1885) by import,
   `UNVERSIONED — registry debt` (no registry identifier invented).
   Relation: composition on one canonical path (field 11); ontologies
   bridged by named theorems, not identified.
3. Context: none specified — abstract small model. No claim about any
   real AI system, corpus, tool or deployed proof system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real evidence
   grounding. Identity commitment is an abstract interface, explicitly
   not a cryptographic construction; stated-value equality is in-model
   support only, not semantic entailment. New Wave VII names in
   namespace VerifiableAI; imported names none redefined.
5. Results inventory: (a) headline PROVED-in-model, conditional on the
   commitment interface and supplied sources/snapshot/trace/tool/claim;
   (b) witness; (c) NEGATIVE boundary; (d) hollow theorem. Stage PARTIAL.
6. Validity domain: Epistemic: trail establishes provenance, inclusion,
   retrieval record, integrity and in-model support as separate
   statuses, not factual truth. Material: not established (values are
   model values). Institutional: who may authenticate sources, curate
   corpus or review contradictions OPEN. Normative: legitimacy of
   relying on the output OPEN (Waves VIII/IX). Non-collapse per entry;
   integrity != support != truth formalised at 1934/1936.
7. ROIE layers: epistemic leg; material/institutional/normative
   explicitly separate and not covered.
8. Assumptions: identity commitment stands for a real binding scheme;
   sources, snapshot, trace, tool call, claim and correct answer
   supplied as named inputs, never presented as derived; stage stays
   PARTIAL. Missing derivations: origin really observed stated value, source reliability, hiding commitment OPEN.
9. Witness: witness_1929: A=executed 5, B=correct 6, distinct commitments. Single canonical path by design (common-path
   requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-leg — source_authentication_drop_NEGATIVE: unauthenticated copy opens own commitment; 1885 unauthenticated history fails binding only via that leg. No declared field silently
    inert; every load-bearing field is shown or its residue stated.
11. Composition and imports: 1928 capstone chain (hence 1921-1927, 1893/1890) + 1885 claimProvenanceBinding1885_PARTIAL.1, provenance_not_truth_hollow. Method: manual proof-term reading
    plus scoped compile under shared lock queued behind Wave VI,
    qualified `#print axioms` only propext/Classical.choice/Quot.sound
    (or none); linear Wave VII chain 1929->1936 importing 1928 capstone
    and 1885 provenance at 1929 (hence 1890-1893, 1881-1884).
12. Representational limitations: origin really observed stated value, source reliability, hiding commitment OPEN. Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: doc/passage/value/origin/query/tool
    codes are Nat model units with no exchange rate to real documents,
    text or tools; encodings carry no security parameter. No ledger
    entry claimed.
14. Revision procedure (in-model): version bump changes snapshot
    commitment (1930); trace version mismatch rejects (1931); nonce
    change rejects tool replay (1932); source removal flips assessment
    (1935).
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave VII rebuild follows
    recovered governing plan; reversal criterion is governing-plan
    change by shehzad.
16. Empirical claim made: none — no empirical claim made. No
    hallucination rate, retrieval quality or source reliability measured.
17. Representational-adequacy requirements: adequacy would require
    authenticated real corpora, semantic-support evaluation against
    human judgment, contradiction/abstention calibration and
    fabricated-citation tests showing the named distinctions; revision
    trigger is evidence a stage distinction cannot represent a real
    evidence-grounding state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — Wave VII follows
    the recovered-plan objectives; label PARTIAL, no upgrade.
    Baseline 2026-12-19.
