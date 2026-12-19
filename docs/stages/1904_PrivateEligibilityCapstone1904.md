# Stage 1904 — PrivateEligibilityCapstone1904

Module: `PrivateEligibilityCapstone1904.lean` (rebuild1897-1904, Wave III). Label: **PARTIAL**
(conditional crypto; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge or publish. Superseded index drafts untouched; salvage
0 keep as-is. Plan read full verbatim (FULL_PLAN_1881_1960_RECOVERED.md
Wave III table + Theorem A + tests table): item confirmed against task steer.

## Plan spec vs built

- Plan: Complete an end-to-end eligibility proof with a private witness; age>=18 demo without birthday/id/address; Theorem A legs.
- Cross-cutting: four tests plus privacy/replay/revocation tests; one
  canonical credential/context/snapshot family across 1897-1904; honest
  PARTIAL conditional crypto (abstract tag interface, not a concrete
  scheme); proof validity never presented as claim truth or admission.
- Built: privateEligibilityAccepted verifying presented possession/signature/bound proofs + predicate + status + empty disclosure; EligibilityVerifierView (no birthDate/govId/address/exact-age field); eligibilityView.
- Headline: privateEligibilityCapstone1904_PARTIAL (Theorem A in-model: completeness, soundness legs, privacy view, purpose/rule binding, replay)
- Witness (Test A): witness_1904: age>=18 accepted end-to-end, disclosed=[]
- NEGATIVE (Test B, same model, named hypothesis dropped): eligibility_soundness_legs_NEGATIVE: wrong secret, unauthorised scope, age17, revoked id8, replay nonce, rule-version change each rejected inside the relation
- Composition (Test C, exact module/theorem): Composes 1897 verifyPossession, 1898 disclose, 1899 predicateView, 1900 rangeView, 1901 verifySignature, 1902 verifyBound, 1903 checkStatus; Phase A/B gate objects (1818/1821/1822) not imported, gate connection is Wave IV; no superseded draft, 0 keep.
- Hollow audit (Test D): eligibility_not_supplied_hollow: secret flip flips capstone; 1900 range agrees with 1899 predicate. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Privacy/replay/revocation test: eligibility_privacy_age18_demo: age20 vs age35, different birthDate/govId/address, identical verifier view, both accepted; accepted_does_not_establish_real_age invariant.
- Remaining gaps: Concrete ZK system + discharged error bounds (1896 registry assumed/open); issuer observation truth; legitimacy of demanding proof (Wave IV/IX). Waves I-II bridging done 2026-12-19 and composed here.

## Semantic specification

1. Phenomenon: Complete an end-to-end eligibility proof with a private witness; age>=18 demo without birthday/id/address; Theorem A legs. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: PrivateEligibility Wave III ontology
   (credential, holder, issuer entry, predicate/range, context, status
   snapshot), `UNVERSIONED — registry debt` (no registry identifier
   invented). Relation: composition within the wave (field 11); Waves I-II ontologies imported at 1897 (both capstones) and bridged by explicit bridge predicates (1897/1901/1902/1903, composed 1904), not identified; Phase A-B audited in the overlap audit.
3. Context: none specified — abstract model. No claim about any real
   person, issuer, institution or deployed system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real credentials.
   Tag arithmetic is an abstract interface, explicitly not a
   cryptographic construction. Name collisions: `Credential` (1897 vs 1884), `IssuerEntry` (1901 vs 1883) and `ProofContext` (1902 vs 1895) are duplicate unqualified names in namespace PrivateEligibility, bridged explicitly, never identified; `Predicate` is a Wave III name, not a Phase A/B gate type.
5. Results inventory: (a) headline privateEligibilityCapstone1904_PARTIAL (Theorem A in-model: completeness, soundness legs, privacy view, purpose/rule binding, replay) PROVED-in-model,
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
   Concrete ZK system + discharged error bounds (1896 registry assumed/open); issuer observation truth; legitimacy of demanding proof (Wave IV/IX). Waves I-II bridging done 2026-12-19 and composed here.
9. Witness: witness_1904: age>=18 accepted end-to-end, disclosed=[]. Single canonical credential family by design
   (common-path requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — eligibility_soundness_legs_NEGATIVE: wrong secret, unauthorised scope, age17, revoked id8, replay nonce, rule-version change each rejected inside the relation. No declared field
    silently inert; every context/scope/bound field is shown
    load-bearing or its residue stated.
11. Composition and imports: Composes 1897 verifyPossession, 1898 disclose, 1899 predicateView, 1900 rangeView, 1901 verifySignature, 1902 verifyBound, 1903 checkStatus; Phase A/B gate objects (1818/1821/1822) not imported, gate connection is Wave IV; no superseded draft, 0 keep. Method: manual proof-term reading
    plus scoped compile 0 errors / 0 warnings under shared lock,
    qualified `#print axioms` only propext/Classical.choice/Quot.sound
    (or none); linear Wave III chain 1897->1904 over 1897 imports of CredentialFoundationCapstone1888 and CryptographicAssumptionRegistry1896. Bridge: all four bridges (1897/1901/1902/1903) composed in privateEligibility_bridge_composition_1904 with Wave I AcceptedForUse and undischarged 1896 registry; demonstration objects do not bridge (privateEligibility_bridge_drop_NEGATIVE), corresponding bridge objects do.
12. Representational limitations: Concrete ZK system + discharged error bounds (1896 registry assumed/open); issuer observation truth; legitimacy of demanding proof (Wave IV/IX). Waves I-II bridging done 2026-12-19 and composed here. Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: attribute values are Nat model units
    with no exchange rate to real ages/incomes; tag values carry no
    security parameter. Wave I/II bridge loss: all four bridges (1897/1901/1902/1903) composed in privateEligibility_bridge_composition_1904 with Wave I AcceptedForUse and undischarged 1896 registry; demonstration objects do not bridge (privateEligibility_bridge_drop_NEGATIVE), corresponding bridge objects do.
    No ledger entry claimed.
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
    index-based stage 1904 topic replaced by recovered-plan Wave III
    objective; label PARTIAL retained, no upgrade. Wave III to Wave I/II rewire 2026-12-19: fields 2/4/11/13 updated. Baseline 2026-12-19.
