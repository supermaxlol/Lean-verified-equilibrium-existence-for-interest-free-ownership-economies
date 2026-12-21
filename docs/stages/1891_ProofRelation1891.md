# Stage 1891 — ProofRelation1891

Module: `ProofRelation1891.lean` (rebuild1889-1896, Wave II). Label: **PARTIAL**
(in-model/interface legs proved; concrete cryptography OPEN, conditional
legs PROVED-CONDITIONAL; status vocabulary per governing plan section 6:
PROVED / PROVED-CONDITIONAL / IMPLEMENTED-TESTED / FORMALLY-LINKED /
PARTIAL / NEGATIVE / OPEN kept distinct, none collapsed). Counts
0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Merged to main; not a tagged release. No hollow security predicate defined.

## Plan spec vs built

- Plan (FULL_PLAN_1881_1960_RECOVERED.md, Wave II): Define the mathematical relation that proofs must establish.
- Cross-cutting: proof establishes relation over committed inputs, not
  input truth, issuer qualification or policy legitimacy; completeness,
  soundness, zero knowledge, binding, hiding, setup and composition are
  separate legs with explicit adversary/assumptions/probability space;
  four tests; one common path (farmer/registry/bank/verifier/herdClaim/
  canonicalEvidence); honest PARTIAL/OPEN.
- Built: ProofRelation R(x,w) six named legs (holder=claimant, evidence event, quantity=statedQuantity, threshold, CanAccess verifier/purpose, allowedFields), ValidStatement, decidable checkRelation with iff.
- Headline: proofRelation1891_PARTIAL
- Witness (Test A): witness_1891: canonical pair checks true, threshold-13 checks false, bank health access denied
- NEGATIVE (Test B, same model, one named hypothesis dropped): relation_leg_drop_NEGATIVE (threshold dropped: erroneousEvidence quantity-5 witness passes weakened relation, fails full; access leg: bank healthCare CanAccess false)
- Composition (Test C, exact module/theorem): 1889 split; 1827 CanAccess/data_boundary_no_cross_purpose; 1824 allowedFields; 1820 erroneousEvidence/valid_rejection_case
- Hollow audit (Test D): relation_not_truth_hollow: validity not a statement field; relation satisfaction does not imply ClaimTrue (overstatedClaim)
- Remaining gaps: Credential authenticity/authority (Wave I), issuer qualification, material truth and legitimacy of asking are separate legs, OPEN here.

## Semantic specification

1. Phenomenon: Define the mathematical relation that proofs must establish. Title checked against content: module contains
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
5. Results inventory: (a) headline proofRelation1891_PARTIAL PROVED-in-model /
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
   concrete scheme; such legs keep stage PARTIAL/OPEN. Gaps: Credential authenticity/authority (Wave I), issuer qualification, material truth and legitimacy of asking are separate legs, OPEN here.
9. Witness: witness_1891: canonical pair checks true, threshold-13 checks false, bank health access denied. Statement exhibits listed legs; proof term applies
   composition theorems in field 11. Single canonical actor/asset path
   by design; household/sector heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — relation_leg_drop_NEGATIVE (threshold dropped: erroneousEvidence quantity-5 witness passes weakened relation, fails full; access leg: bank healthCare CanAccess false). Inert fields and
    translation loss in fields 12/13 where they apply; no declared
    field silently inert (hollow audit Test D).
11. Composition and imports: 1889 split; 1827 CanAccess/data_boundary_no_cross_purpose; 1824 allowedFields; 1820 erroneousEvidence/valid_rejection_case. Method: manual proof-term reading
    at build time (2026-12-19) plus compile; import is only previous
    Wave II stage (linear chain over Phase B 1828 and, from 1889, Wave I capstone 1888).
12. Representational limitations: Credential authenticity/authority (Wave I), issuer qualification, material truth and legitimacy of asking are separate legs, OPEN here. Metadata, timing, side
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
