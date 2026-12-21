# Stage 1889 — PublicPrivateStatementSplit1889

Module: `PublicPrivateStatementSplit1889.lean` (rebuild1889-1896, Wave II). Label: **PARTIAL**
(in-model/interface legs proved; concrete cryptography OPEN, conditional
legs PROVED-CONDITIONAL; status vocabulary per governing plan section 6:
PROVED / PROVED-CONDITIONAL / IMPLEMENTED-TESTED / FORMALLY-LINKED /
PARTIAL / NEGATIVE / OPEN kept distinct, none collapsed). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main; not a tagged release. No hollow security predicate defined.

## Plan spec vs built

- Plan (FULL_PLAN_1881_1960_RECOVERED.md, Wave II): Separate public statements from private witnesses.
- Cross-cutting: proof establishes relation over committed inputs, not
  input truth, issuer qualification or policy legitimacy; completeness,
  soundness, zero knowledge, binding, hiding, setup and composition are
  separate legs with explicit adversary/assumptions/probability space;
  four tests; one common path (farmer/registry/bank/verifier/herdClaim/
  canonicalEvidence); honest PARTIAL/OPEN.
- Built: PublicStatement/PrivateWitness/StatementSplit, publicView, canonical split (registry, ownershipRecognition, ruleV1, threshold 10, nonce 42; farmer, canonicalEvidence, quantity 12), finite-coin probEvent with counting lemmas (nonneg, le_one, eq_one, eq_zero, exists_of_pos, union bound).
- Headline: publicPrivateStatementSplit1889_PARTIAL
- Witness (Test A): witness_1889: public view invariant under witness quantity/randomness change; Phase B capstone legs on same path
- NEGATIVE (Test B, same model, one named hypothesis dropped): split_drop_NEGATIVE (split dropped: leakyView distinguishes quantity 12 vs 20, publicView does not)
- Composition (Test C, exact module/theorem): 1828 witness_1828; 1827 witness_1827/data_boundary_no_cross_purpose; 1813 canonical_claim_grounded via herdClaim. Wave I rewiring done 2026-12-19: 1889 imports CredentialFoundationCapstone1888; StatementMatchesVerifiableClaim bridges PublicStatement/canonicalStatement to VerifiableClaim/canonicalVerifiableClaim via 1881 MatchesPhaseAClaim, composing credentialFoundationCapstone1888_PARTIAL (statement_verifiableClaim_bridge_1889, witness_1889_waveI_bridge, statement_bridge_drop_NEGATIVE, statement_bridge_not_supplied_hollow)
- Hollow audit (Test D): split_not_quantity_hollow: threshold satisfied by 12 and 20, statement does not determine quantity; nonce/ruleVersion operative for 1895
- Remaining gaps: No credential/issuer leg yet (Wave I), no proof object yet (1891-1892); view invariance is by construction of the interface, not a cryptographic guarantee.

## Semantic specification

1. Phenomenon: Separate public statements from private witnesses. Title checked against content: module contains
   exactly the objects/results above, no downstream wave material.
2. Ontologies and relation: InstitutionalAccessControl Phase A/B ontology
   plus Wave II proof-foundation ontology, `UNVERSIONED — registry debt`
   (seed entry needed: public statement/private witness/proof relation/
   assumption registry; no registry identifier invented). Relation:
   composition (earlier theorems applied inside this stage, field 11).
   Wave I credential ontology imported at 1889 via CredentialFoundationCapstone1888 and bridged (StatementMatchesVerifiableClaim via 1881 MatchesPhaseAClaim), not identified; this stage inherits that bridge through the linear chain.
3. Context: none specified — abstract model. No institutional validity
   beyond the model's own rules; no claim about any real jurisdiction,
   institution, deployment or cryptographic implementation.
4. Definitions: load-bearing definitions in Built above; stipulative
   interfaces in-model, operational only as counted finite-coin checks;
   constitutive only inside the modelled rule system for access legs,
   stipulative as a model of real institutions. Inherited definitions
   cited to earlier stage notes, not reclassified. Name collisions:
   `Claim` is Phase A claim, bridged to Wave I `VerifiableClaim` at 1889 via `MatchesPhaseAClaim`; preserved subject/quantity/predicate/kind/threshold, lost claim id/asserted-at and verifier/purpose/rule-version/nonce/as-of.
5. Results inventory: (a) headline publicPrivateStatementSplit1889_PARTIAL PROVED-in-model /
   PROVED-CONDITIONAL as stated; (b) witness theorem; (c) NEGATIVE
   boundary theorem. Stage PARTIAL; concrete cryptography OPEN;
   IMPLEMENTED-TESTED and FORMALLY-LINKED not claimed.
6. Validity domain: Epistemic: relation/verification legs in-model.
   Institutional: access/purpose legs in-model only. Material: not
   established (proof over inputs is not input truth). Normative:
   legitimacy of asking/policy OPEN. Non-collapse per entry.
7. ROIE layers: epistemic and institutional legs; material/normative
   explicitly separate. Invariants: evidence/proof integrity does not
   establish factual truth, satisfied by construction in statements;
   others by absence, disclosed as absence not passes.
8. Assumptions: proof systems, adversaries, simulators, coin lists,
   error bounds and assumption predicates supplied/stipulated as named;
   supplied security properties never presented as derived for a
   concrete scheme; such legs keep stage PARTIAL/OPEN. Gaps: No credential/issuer leg yet (Wave I), no proof object yet (1891-1892); view invariance is by construction of the interface, not a cryptographic guarantee.
9. Witness: witness_1889: public view invariant under witness quantity/randomness change; Phase B capstone legs on same path. Statement exhibits listed legs; proof term applies
   composition theorems in field 11. Single canonical actor/asset path
   by design; household/sector heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — split_drop_NEGATIVE (split dropped: leakyView distinguishes quantity 12 vs 20, publicView does not). Inert fields and
    translation loss in fields 12/13 where they apply; no declared
    field silently inert (hollow audit Test D).
11. Composition and imports: 1828 witness_1828; 1827 witness_1827/data_boundary_no_cross_purpose; 1813 canonical_claim_grounded via herdClaim. Wave I rewiring done 2026-12-19: 1889 imports CredentialFoundationCapstone1888; StatementMatchesVerifiableClaim bridges PublicStatement/canonicalStatement to VerifiableClaim/canonicalVerifiableClaim via 1881 MatchesPhaseAClaim, composing credentialFoundationCapstone1888_PARTIAL (statement_verifiableClaim_bridge_1889, witness_1889_waveI_bridge, statement_bridge_drop_NEGATIVE, statement_bridge_not_supplied_hollow). Method: manual proof-term reading
    at build time (2026-12-19) plus compile; import is only previous
    Wave II stage (linear chain over Phase B 1828 and, from 1889, Wave I capstone 1888).
12. Representational limitations: No credential/issuer leg yet (Wave I), no proof object yet (1891-1892); view invariance is by construction of the interface, not a cryptographic guarantee. Metadata, timing, side
    channels, key management and implementation leakage not modelled;
    excluded attributes borne by affected parties in any real adoption.
13. Translation and loss audit: Wave I bridge at 1889
    (StatementMatchesVerifiableClaim via MatchesPhaseAClaim);
    preserved subject/quantity/predicate/kind/threshold, lost claim
    id/asserted-at and verifier/purpose/rule-version/nonce/as-of.
    Bridge, not identification. No ledger entry claimed.
14. Revision procedure (in-model): none — absence disclosed for proof
    contexts; appeal/review of gate decisions is Phase D / Wave IV,
    not established here. Contestability inside this module: no.
15. Revision procedure (research): definitions revisable by programme
    owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and
    four tests re-run; decision record: Wave II rebuild follows
    recovered governing plan; reversal criterion is governing-plan
    change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require a
    concrete scheme with registered assumptions, implementation and
    deployment evidence showing the named separations; revision trigger
    is a distinguisher/adversary breaking a stated bound. No falsifier
    invented for in-model results.
18. Changed statements: Wave II to Wave I rewire 2026-12-19 (1889 import + bridge quartet; fields 2/4/11/13 updated in every Wave II note); baseline 2026-12-19. Label PARTIAL, concrete cryptography OPEN.
