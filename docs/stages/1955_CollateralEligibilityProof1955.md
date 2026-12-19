# Stage 1955 — CollateralEligibilityProof1955

Module: `CollateralEligibilityProof1955.lean` (rebuild1953-1960, Wave X rewire). Label: **PARTIAL**.
Counts 0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL unchanged.
Local rewire only: no push, CI, merge or publish. Originals remain in
`workspace/drafts-1953-1960/` (unsuffixed names); this directory is the
renamed, repointed copy. Namespace `Stage1955` kept; header
normalised to `Author: Shehzad Ahmed`.

## Plan spec vs built

- Plan (FULL_PLAN_1881_1960 Wave X, via NOTES.md item confirmation):
  collateral condition without unrelated assets.
- Built: original headline/witness/NEGATIVE statements unchanged, plus
  rewire bridge theorems to Waves I–IX/main (below).
- Headline: eligible_spec; bridge eligible_predicate_bridge/bridge_witness_1955.
- Witness (Test A): bridge witness applying the bridge headline on the
  one dated tuple (asset 7, share 40≥25, coverage 70≥60, capacity
  50+30≤90, rulebook v2, milestone event 100 at date 20, amount 45).
- NEGATIVE (Test B, same model, named hypothesis dropped): encumbered_NEGATIVE, shortfall_NEGATIVE; bridge_encumbered_NEGATIVE (dropped encumbrance).
- Composition (Test C, exact module/theorem): 1954 proof_spec; 1899 predicateView_result_iff (Attr.balance predicate); 1898 disclosure exclusion.
- Hollow audit (Test D): bridge_not_supplied_hollow: same net coverage from different value/haircut, same bridged credential. No conclusion is merely a supplied
  hypothesis, structure field or unfolded definition.
- Remaining gaps: cryptographic soundness/zero-knowledge simulation
  OPEN (privacy legs are definitional view-independence); authenticity,
  valuation, income, rule checks and recognised state supplied;
  material/normative validity not established; no deployed
  credential/proof implementation. Stage PARTIAL.

## Semantic specification

1. Phenomenon: collateral condition without exposing unrelated assets
2. Ontologies and relation: Stage 1954 ownership ontology; exact overlap with existing `CollateralConstraint` (borrowing bound from pledged land) and `ClaimPriorityAndAssetEncumbrance` (prior claims) named, not duplicated; relation `composition` where a prior
   theorem is applied in a proof term, otherwise `single`. Registry:
   UNVERSIONED — registry debt (no invented tag).
3. Context: none specified — abstract model; no claim about any real
   jurisdiction, institution, issuer, contract or period.
4. Definitions: `CollateralClaim`, `Coverage`, `Eligible`. Stipulative as code; constitutive only inside the
   modelled rule system, never for a real institution.
5. Results inventory: (a) headline `eligible_spec`; (b) `eligible_view`; (c) NEGATIVEs `encumbered_NEGATIVE`, `shortfall_NEGATIVE`. All PARTIAL as a stage; NEGATIVE entries
   labelled NEGATIVE; cryptographic soundness/zero-knowledge OPEN.
   Rewire bridge results (2026-12-19): `eligible_predicate_bridge`, `bridge_witness_1955`, `bridge_encumbered_NEGATIVE`, `bridge_not_supplied_hollow`.
6. Validity domain: institutional/epistemic inside the model only;
   material and normative validity NOT established (non-collapse).
7. ROIE layers: recognition/evidence and institutional gate layers;
   material layer explicitly not covered; invariants by construction:
   recognition does not establish existence or truth.
8. Assumptions: value, haircut, prior claim and required coverage supplied; valuation truth OPEN. Supplied outcomes are named, never derived
   silently; each supplied field keeps the stage PARTIAL.
9. Witness: value 100, haircut 20, prior claim 10, required 60. Headline applied in the witness statement.
10. NEGATIVEs: prior encumbrance dropped from the calculation (kind a); shortfall. Kind (a) dropped-hypothesis unless stated.
11. Composition and imports: `Stage1954.proof_spec` in `eligible_spec`;
   rewire imports `PredicateEligibilityProof1899`. Bridge
   `collateralCredOf` encodes net coverage as the `Attr.balance`
   attribute; `eligible_predicate_bridge` composes 1899
   `predicateView_result_iff` and 1898 disclosure exclusion.
12. Representational limitations: no price formation, liquidation, or legal enforceability; coverage is arithmetic on supplied values.
13. Translation and loss audit: only net coverage crosses as a
   balance attribute; value, haircut and prior claim separately, and
   the ownership portfolio, stay private-side. Predicate view reveals
   threshold and Boolean only.
14. Revision procedure (in-model): none — absence disclosed;
    contestability inside the model is not established.
15. Revision procedure (research): revise only with re-audit of every
    downstream stage 1953-1960 and label re-check; no ontology decision
    recorded beyond composition over juxtaposition.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: a concrete credential/proof
    implementation with measured soundness and leakage would be required
    before any adequacy claim; revision trigger is such an implementation
    disagreeing with these relations.
18. Changed statements: rewire 2026-12-19 — module renamed with stage
   suffix, moved to rebuild1953-1960, imports repointed to Waves I-IX/main
   and bridge theorems added (fields 5/11/13); original headline,
   witness and NEGATIVE statements unchanged. Baseline 2026-12-19.
