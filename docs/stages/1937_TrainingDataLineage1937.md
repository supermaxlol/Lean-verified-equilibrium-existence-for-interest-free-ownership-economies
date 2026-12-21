# Stage 1937 — TrainingDataLineage1937

Module: `TrainingDataLineage1937.lean` (rebuild1937-1944, Wave VIII). Label: **PARTIAL**
(conditional; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge, CI or publish. Plan read full verbatim
(FULL_PLAN_1881_1960_RECOVERED.md Wave VIII table + assurance-chain
paragraph + Section 5 assurance chain + Section 6 tests/status
vocabulary + Section 8 receipt + milestone F): item confirmed against
task steer (training lineage/process/evaluation/routing/stochastic/
runtime compiler/posthoc online/certificate; assurance chain separate).

## Plan spec vs built

- Plan: Track declared training-data sources and transformations.
- Cross-cutting: four tests; one canonical path across 1921-1944
  (model (10,1) weights [3,5], request nonce 77 tokens [4,9], greedy
  output 5, correct answer 6, sources A/B contradiction, lineage
  201/202, procedure 3/100 steps/seed 42, evaluation 2-of-3, routing
  policy 1, sampling temperature 2 seed 42, spec-only assurance
  chain, online reliance 10/10 vs post-hoc 20/10); honest PARTIAL
  conditional (identity commitment interface); no assurance level,
  timing, lineage, attestation, evaluation or routing leg collapsed
  into execution, deployment or truth.
- Built: TrainingSource/TrainingLineage committed via Stage 1890 interface; lineageComplete = nonempty + every source authenticated with declared transform + opening. Canonical lineage for model (10,1), sources 201/202.
- Headline: trainingDataLineage1937_canonical_check_PARTIAL
- Witness (Test A): witness_1937: recorded sources, same model executes 5, distinct encodings.
- NEGATIVE (Test B, same model, named leg dropped): lineage_declaration_not_verification_NEGATIVE: unauthenticated lineage opens own commitment yet incomplete; undeclared transform and empty lineage incomplete.
- Composition (Test C, exact module/theorem): 1936 evidenceGroundedOutputCapstone1936_PARTIAL.2.1 + canonicalCertificate legs; 1922 canonicalIdentity; 1890 identityCommitment via 1921 pattern.
- Hollow audit (Test D): lineage_not_supplied_hollow: origin/authentication flips flip commitment/completeness. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Remaining gaps: declared vs actually-used/lawful/accurate training data, data rights/consent, deduplication/contamination OPEN.

## Semantic specification

1. Phenomenon: Track declared training-data sources and transformations. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: VerifiableAI Wave VIII ontology joining
   Wave VI execution (1921-1928), Wave VII evidence (1929-1936) and
   Wave I provenance (1885, via 1929) by import,
   `UNVERSIONED — registry debt` (no registry identifier invented).
   Relation: composition on one canonical path (field 11); ontologies
   bridged by named theorems, not identified. Assurance levels are
   distinct constructors/legs, never identified.
3. Context: none specified — abstract small model. No claim about any
   real AI system, training run, benchmark, router, sampler, compiler
   or deployment may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real AI assurance.
   Identity commitment is an abstract interface, explicitly not a
   cryptographic construction. New Wave VIII names in namespace
   VerifiableAI; imported names none redefined.
5. Results inventory: (a) headline PROVED-in-model, conditional on the
   commitment interface and supplied lineage/run/cases/routing/seed/
   chain/timing records; (b) witness; (c) NEGATIVE boundary;
   (d) hollow theorem. Stage PARTIAL; no PROVED, IMPLEMENTED-TESTED
   or FORMALLY-LINKED claim (plan Section 6 vocabulary).
6. Validity domain: Epistemic: declaration completeness only. Material: not established. Institutional: who may authenticate training sources OPEN. Normative: lawful/ethical data use OPEN (Wave IX). Non-collapse per entry.
7. ROIE layers: epistemic leg; material/institutional/normative
   explicitly separate and not covered.
8. Assumptions: identity commitment stands for a real binding scheme;
   records supplied as named inputs, never presented as derived from
   reality; stage stays PARTIAL. Missing derivations: declared vs actually-used/lawful/accurate training data, data rights/consent, deduplication/contamination OPEN.
9. Witness: witness_1937: recorded sources, same model executes 5, distinct encodings. Single canonical path by design (common-path
   requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-leg — lineage_declaration_not_verification_NEGATIVE: unauthenticated lineage opens own commitment yet incomplete; undeclared transform and empty lineage incomplete. No declared field silently
    inert; every load-bearing field is shown or its residue stated.
11. Composition and imports: 1936 evidenceGroundedOutputCapstone1936_PARTIAL.2.1 + canonicalCertificate legs; 1922 canonicalIdentity; 1890 identityCommitment via 1921 pattern. Method: manual proof-term reading
    plus scoped compile under shared lock queued behind Wave VII,
    qualified `#print axioms` only propext/Classical.choice/Quot.sound
    (or none); linear Wave VIII chain 1937->1944 importing 1936
    capstone (hence 1921-1935, 1885, 1890).
12. Representational limitations: declared vs actually-used/lawful/accurate training data, data rights/consent, deduplication/contamination OPEN. Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: source/procedure/policy/temperature/
    time codes are Nat model units with no exchange rate to real data,
    training, benchmarks, samplers or clocks; encodings carry no
    security parameter. No ledger entry claimed.
14. Revision procedure (in-model): version/nonce/seed/time flips reject
    or flip the named leg (1938-1943 hollow theorems); chain leg flips
    flip completeness only jointly (1942).
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave VIII rebuild follows
    recovered governing plan; reversal criterion is governing-plan
    change by shehzad.
16. Empirical claim made: none — no empirical claim made. No training,
    evaluation, routing, sampling, compiler or latency behaviour
    measured.
17. Representational-adequacy requirements: adequacy would require
    authenticated real lineage/attestation/evaluation/routing records,
    seed-commitment and sampler tests, compiler-equivalence evidence
    and timing measurements showing the named distinctions; revision
    trigger is evidence a stage distinction cannot represent a real
    assurance state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — Wave VIII follows
    the recovered-plan objectives; label PARTIAL, no upgrade.
    Baseline 2026-12-19.
