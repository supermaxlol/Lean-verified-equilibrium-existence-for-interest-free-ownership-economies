# Stage 1898 — SelectiveDisclosure1898

Module: `SelectiveDisclosure1898.lean` (rebuild1897-1904, Wave III). Label: **PARTIAL**
(conditional crypto; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge or publish. Superseded index drafts untouched; salvage
0 keep as-is. Plan read full verbatim (FULL_PLAN_1881_1960_RECOVERED.md
Wave III table + Theorem A + tests table): item confirmed against task steer.

## Plan spec vs built

- Plan: Reveal only explicitly permitted credential attributes.
- Cross-cutting: four tests plus privacy/replay/revocation tests; one
  canonical credential/context/snapshot family across 1897-1904; honest
  PARTIAL conditional crypto (abstract tag interface, not a concrete
  scheme); proof validity never presented as claim truth or admission.
- Built: disclose projection by permitted list; disclose_subset_permitted; disclose_excludes_unpermitted.
- Headline: selectiveDisclosure1898_PARTIAL
- Witness (Test A): witness_1898: disclose [age] = [(age,20)]; disclose [] = []
- NEGATIVE (Test B, same model, named hypothesis dropped): disclosure_permission_drop_NEGATIVE: permitting govId discloses it; protection is the permitted list
- Composition (Test C, exact module/theorem): 1897 Credential/witnessCred composed; Phase B 1824 project/allowedFields and 1827 CanAccess audited (institutional data, not credential presentation); superseded ThresholdEligibility1898 0 keep.
- Hollow audit (Test D): disclosure_not_supplied_hollow: same credential, [] vs [age] differ. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Privacy/replay/revocation test: disclosure_privacy_view_not_determining + disclosure_hides_identity_attributes: govId/address/birthDate absent at any value when unpermitted.
- Remaining gaps: Cryptographic hiding of undisclosed attributes in a real presentation; Wave IV minimum-disclosure policy on requests.

## Semantic specification

1. Phenomenon: Reveal only explicitly permitted credential attributes. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: PrivateEligibility Wave III ontology
   (credential, holder, issuer entry, predicate/range, context, status
   snapshot), `UNVERSIONED — registry debt` (no registry identifier
   invented). Relation: composition within the wave (field 11); Waves
   I-II and Phase A-B ontologies bridged in the overlap audit, not
   identified.
3. Context: none specified — abstract model. No claim about any real
   person, issuer, institution or deployed system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real credentials.
   Tag arithmetic is an abstract interface, explicitly not a
   cryptographic construction. Name collisions: `Credential`,
   `Predicate`, `ProofContext` are new Wave III names in namespace
   PrivateEligibility, not Phase A/B gate types.
5. Results inventory: (a) headline selectiveDisclosure1898_PARTIAL PROVED-in-model,
   conditional on the tag interface; (b) witness; (c) NEGATIVE
   boundary; (d) hollow theorem; (e) privacy/replay/revocation test.
   Stage PARTIAL.
6. Validity domain: Institutional: issuer authority scope and rule
   version in-model. Epistemic: proof establishes relation over
   recorded attributes, not observation truth. Material: not
   established (attributes are model values). Normative: legitimacy of
   demanding the proof OPEN (Wave IV/IX). Non-collapse per entry.
7. ROIE layers: institutional and epistemic legs; material/normative
   explicitly separate and not covered.
8. Assumptions: tag interface stands for a real signature/ZK scheme;
   registry entry, context and snapshot supplied as named inputs, never
   presented as derived; stage stays PARTIAL. Missing derivations:
   Cryptographic hiding of undisclosed attributes in a real presentation; Wave IV minimum-disclosure policy on requests.
9. Witness: witness_1898: disclose [age] = [(age,20)]; disclose [] = []. Single canonical credential family by design
   (common-path requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — disclosure_permission_drop_NEGATIVE: permitting govId discloses it; protection is the permitted list. No declared field
    silently inert; every context/scope/bound field is shown
    load-bearing or its residue stated.
11. Composition and imports: 1897 Credential/witnessCred composed; Phase B 1824 project/allowedFields and 1827 CanAccess audited (institutional data, not credential presentation); superseded ThresholdEligibility1898 0 keep. Method: manual proof-term reading
    plus scoped compile 0 errors / 0 warnings under shared lock,
    qualified `#print axioms` only propext/Classical.choice/Quot.sound
    (or none); linear Wave III chain 1897->1904.
12. Representational limitations: Cryptographic hiding of undisclosed attributes in a real presentation; Wave IV minimum-disclosure policy on requests. Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: attribute values are Nat model units
    with no exchange rate to real ages/incomes; tag values carry no
    security parameter. No ledger entry claimed.
14. Revision procedure (in-model): rule-version change rejects old
    proofs (1902); issuer scope and snapshot epoch revisable only
    outside this stage; appeal/correction is Wave IV.
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave III rebuild follows
    recovered governing plan over superseded index drafts (0 keep);
    reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require a
    concrete scheme's assumption registry, error bounds and measured
    prover/verifier costs showing the named distinctions; revision
    trigger is evidence a stage distinction cannot represent a real
    presentation state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1898 topic replaced by recovered-plan Wave III
    objective; label PARTIAL retained, no upgrade. Baseline 2026-12-19.
