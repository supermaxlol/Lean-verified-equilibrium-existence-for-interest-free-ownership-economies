# Stage 1918 — CredentialRecoveryAndKeyRotation1918

Module: `CredentialRecoveryAndKeyRotation1918.lean` (rebuild1913-1920, Wave V). Label: **PARTIAL**
(conditional; in-model legs proved, gaps in fields 5/8/12). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged. No repo
edit, push, merge, CI or publish. Superseded index drafts untouched; salvage
0 keep as-is. Plan read full verbatim (FULL_PLAN_1881_1960_RECOVERED.md
Wave V table, Theorem B, tests table, failure mode 3 correlation):
item confirmed against task steer.

## Plan spec vs built

- Plan: Recover credentials and change keys without exposing permanent identity links.
- Cross-cutting: four tests plus privacy/correlation/collusion-facing
  tests; one canonical holder/credential/request/context/receipt path
  across 1897-1912 joined to three relationships (registry, bank,
  university); honest PARTIAL conditional (abstract tag interface, not
  a concrete scheme); proof validity never presented as claim truth,
  admission, or rule legitimacy; no global identifier by default.
- Built: shareSum/recoveryAccepted threshold 2; rotatedCred new id 17 new key publicKeyOf 77.
- Headline: credentialRecoveryAndKeyRotation1918_canonical_check_PARTIAL
- Witness (Test A): witness_1918: shares [20,22] recover 42; new secret possession + full eligibility accept; pairwise id changes.
- NEGATIVE (Test B, same model, named hypothesis dropped): recovery_rotation_drop_NEGATIVE: one/wrong shares fail; old secret rejected; retained id = permanent link.
- Composition (Test C, exact module/theorem): 1897 makePossession/verifyPossession/possession_completeness; 1904 privateEligibilityAccepted/eligibilityView; 1901 signatureTag; 1902 bindProof; 1913 pairwiseId. No superseded draft, 0 keep.
- Hollow audit (Test D): rotation_not_supplied_hollow: completeness for new secret, old rejected same cred. No conclusion is a supplied
  hypothesis, structure field or unfolded definition alone.
- Privacy test: rotation_privacy_not_determining: view identical, id/key changed.
- Remaining gaps: share distribution, guardian honesty, reissuance policy OPEN.

## Semantic specification

1. Phenomenon: Recover credentials and change keys without exposing permanent identity links. Title checked against content: module contains
   exactly the objects/results above.
2. Ontologies and relation: CrossInstitutionPrivacy Wave V ontology
   joining PrivateEligibility (1897-1904), PrivacyGate (1905-1912) and
   InstitutionalAccessControl (1813-1880) objects by import,
   `UNVERSIONED — registry debt` (no registry identifier invented).
   Relation: composition on one canonical path (field 11); ontologies
   bridged by named theorems, not identified.
3. Context: none specified — abstract model. No claim about any real
   person, issuer, institution or deployed system may be drawn.
4. Definitions: load-bearing definitions in Built above;
   operational-in-model, stipulative as a model of real presentations.
   Tag arithmetic is an abstract interface, explicitly not a
   cryptographic construction. New Wave V names in namespace
   CrossInstitutionPrivacy; imported names none redefined.
5. Results inventory: (a) headline PROVED-in-model, conditional on the
   tag interface and supplied policy/governance inputs; (b) witness;
   (c) NEGATIVE boundary; (d) hollow theorem; (e) privacy test.
   Stage PARTIAL.
6. Validity domain: Institutional: relationship, domain, scope,
   consent and gate legs in-model. Epistemic: proof establishes the
   relation over recorded attributes, not observation truth. Material:
   not established (attributes are model values). Normative: legitimacy
   of demanding the proof and of the underlying rule OPEN (Wave IX).
   Non-collapse per entry.
7. ROIE layers: institutional and epistemic legs; material/normative
   explicitly separate and not covered.
8. Assumptions: tag interface stands for a real PRF/signature/ZK
   scheme; snapshot, registry entry and governance supplied as named
   inputs, never presented as derived; stage stays PARTIAL. Missing
   derivations: share distribution, guardian honesty, reissuance policy OPEN.
9. Witness: witness_1918: shares [20,22] recover 42; new secret possession + full eligibility accept; pairwise id changes. Single canonical path by design (common-path
   requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — recovery_rotation_drop_NEGATIVE: one/wrong shares fail; old secret rejected; retained id = permanent link. No declared field
    silently inert; every load-bearing field is shown or its residue
    stated.
11. Composition and imports: 1897 makePossession/verifyPossession/possession_completeness; 1904 privateEligibilityAccepted/eligibilityView; 1901 signatureTag; 1902 bindProof; 1913 pairwiseId. Method: manual proof-term reading
    plus scoped compile under shared lock, qualified `#print axioms`
    only propext/Classical.choice/Quot.sound (or none); linear Wave V
    chain 1913->1920 importing Wave IV capstone 1912 (hence III+IV).
12. Representational limitations: share distribution, guardian honesty, reissuance policy OPEN. Excluded attributes borne by
    affected parties in any real adoption; this abstract model
    represents none of them.
13. Translation and loss audit: attribute values are Nat model units
    with no exchange rate to real ages/incomes; tag values and purpose
    codes carry no security parameter. No ledger entry claimed.
14. Revision procedure (in-model): rule-version change rejects old
    domain proofs (1914); key rotation reissues under new id/key
    (1918); consent is per-presentation (1919).
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave V rebuild follows
    recovered governing plan over superseded index drafts (0 keep);
    reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require a
    concrete scheme's assumption registry, error bounds, measured
    prover/verifier costs and cross-institution correlation/collusion/
    metadata tests showing the named distinctions; revision trigger is
    evidence a stage distinction cannot represent a real gate/proof
    state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded
    index-based stage 1918 topic replaced by recovered-plan Wave V
    objective; label PARTIAL retained, no upgrade. Baseline 2026-12-19.
