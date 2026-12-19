# Stage 1873 — GovernmentPolicyChoice1873

Module: `GovernmentPolicyChoice1873.lean` (`formal/`, Phase J). Label: **PARTIAL**
(in-model legs proved; gaps in fields 5/8/12). Counts 0 closed-conditional /
2 NEGATIVE-bounded / 10 PARTIAL unchanged. Merged to main with Phases B-J (1821-1880); no tag, release,
publish or Zenodo. Author: Shehzad Ahmed.
Superseded index drafts untouched; salvage 0 keep as-is.
Plan read full verbatim (FULL_PLAN_1813_1880_RECOVERED.md Phase J, lines
620-640): item confirmed against task steer.

## Plan spec vs built

- Plan: explicit government decision mechanism: representation seats, approval ballots, constitutional limits, veto, administrative capacity, capture boost; not a welfare maximizer declared optimal.
- Cross-cutting: four tests; one common path (farmer/registry/bank/verifierInst/auditorInst/ruleAuthority/herdClaim/canonicalMatrix/canonicalNetwork, Stage 1803/1810 dated witness, Stage 1812 policy accounting); honest PARTIAL/OPEN; exact Phase A-I rebuild composed (1873 imports 1864+1868+1812, 1876 imports 1872 completing A-I); supplied policy never presented as derived.
- Built: PolicyProposal/decodeProposal into exact 1812 Policy (Fin 2), GovernmentMechanism, proposalScore, proposalEligible, chooseProposal with soundness/maximality/existence lemmas.
- Headline: governmentPolicyChoice1873_PARTIAL (mechanism chooses A, decoded derived policy = 1812 witnessPolicy, public balance 0 on 1803/1810 path, welfare B/C higher, rule influence/gate count/viability legs); chooseProposal_eligible; chooseProposal_score_max
- Witness (Test A): witness_1873: scores A5 B2 C3 D5 E8, only A/B eligible, margin 3
- NEGATIVE (Test B, same model, named hypothesis dropped): gov_mechanism_leg_drop_NEGATIVE (drop tax cap: C eligible; drop veto: E wins; drop capacity: D eligible; capture boost 4>margin: B wins; derived floor inert in 1812)
- Composition (Test C, exact module/theorem): 1812 Policy/witnessPolicy/headline_witness/floorRule_inert_NEGATIVE (composes 1803 dated + 1810 witness); 1868 ruleInfluence; 1866 gateCount; 1864 capstone viability (A-G); Phase I interface via capture/veto inputs, composed from 1876. Superseded index draft 0 keep.
- Hollow audit (Test D): choice_not_supplied_policy_hollow: same proposals/ballots choose A/E/B by veto/capture legs; supplied policy value != derived. No conclusion is a supplied hypothesis, structure field or unfolded definition alone.
- Remaining gaps: Ballots/seats/limits/veto/capacity/capture stipulated; preference and representation formation, legitimacy, Phase I derivation of capture inputs OPEN.

## Semantic specification

1. Phenomenon: explicit government decision mechanism: representation seats, approval ballots, constitutional limits, veto, administrative capacity, capture boost; not a welfare maximizer declared optimal. Title checked against content: module contains exactly the objects/results above.
2. Ontologies and relation: InstitutionalAccessControl Phase A-I ontology plus Stage 1803/1810/1812 policy economy, `UNVERSIONED — registry debt` (no registry identifier invented). Relation: composition (earlier theorems applied inside this stage, named in field 11); repo political-economy ontologies bridged in the overlap audit, not identified.
3. Context: none specified — abstract model. No claim about any real jurisdiction, institution, market or period may be drawn.
4. Definitions: load-bearing definitions in Built above; operational-in-model, stipulative as a model of real institutions. Inherited definitions cited to earlier stage notes. Name collisions: `PolicyProposal`/`GovernmentMechanism` new Phase J, not Stage 1812 `Policy` (decoded into it, not identified); `captureMargin` derived margin, not a calibrated phase boundary.
5. Results inventory: (a) headline governmentPolicyChoice1873_PARTIAL PROVED-in-model; (b) witness; (c) NEGATIVE boundary; (d) hollow theorem. Stage PARTIAL.
6. Validity domain: Institutional: mechanism/authority/gate semantics in-model. Epistemic: recognition/classification legs rest on admissible evidence, not truth. Material: not established (stocks/scores are model quantities; 1812 accounting is model accounting). Normative: legitimacy of mechanism, limits and aggregation OPEN, not settled by choice or fixed point. Non-collapse per entry.
7. ROIE layers: Institutional and epistemic legs; material/normative explicitly separate and not covered.
8. Assumptions: mechanism inputs (seats, ballots/rankings, limits, veto, capacity, capture) and dynamics stipulated as named; supplied objects never presented as derived; stage stays PARTIAL. Missing derivations: Ballots/seats/limits/veto/capacity/capture stipulated; preference and representation formation, legitimacy, Phase I derivation of capture inputs OPEN.
9. Witness: witness_1873: scores A5 B2 C3 D5 E8, only A/B eligible, margin 3. Single canonical actor/asset/event family by design (common-path requirement); heterogeneity not claimed.
10. NEGATIVEs: (a) dropped-hypothesis — gov_mechanism_leg_drop_NEGATIVE (drop tax cap: C eligible; drop veto: E wins; drop capacity: D eligible; capture boost 4>margin: B wins; derived floor inert in 1812). No declared field silently inert except Stage 1812 floorRule, whose inertness is itself proved and composed at 1873.
11. Composition and imports: 1812 Policy/witnessPolicy/headline_witness/floorRule_inert_NEGATIVE (composes 1803 dated + 1810 witness); 1868 ruleInfluence; 1866 gateCount; 1864 capstone viability (A-G); Phase I interface via capture/veto inputs, composed from 1876. Method: manual proof-term reading plus scoped compile 0 errors / 0 warnings under shared lock, qualified `#print axioms` only propext/Classical.choice/Quot.sound (or none); linear Phase J chain 1873->1880.
12. Representational limitations: Ballots/seats/limits/veto/capacity/capture stipulated; preference and representation formation, legitimacy, Phase I derivation of capture inputs OPEN. Excluded attributes borne by affected parties in any real adoption; this abstract model represents none of them.
13. Translation and loss audit: proposal per-mille decode into Stage 1812 policy is exact at the witness and stated as decode, not identity of ontologies; Nat capacity units bridged to real reserves without exchange rate. No ledger entry claimed.
14. Revision procedure (in-model): appeal route Phase D (1837-1844); rule amendment Stage 1849/1872, legitimacy OPEN; mechanism legs (veto, limits, capacity) revisable only outside this stage's dynamics.
15. Revision procedure (research): definitions revisable by programme owner under ROIE Sections 7.2/9.7/11 with downstream re-audit and four tests re-run; decision record: Phase J rebuild follows recovered governing plan over superseded index drafts (0 keep); reversal criterion is governing-plan change by shehzad.
16. Empirical claim made: none — no empirical claim made.
17. Representational-adequacy requirements: adequacy would require an adopting system's actual representation, ballots, limits, vetoes, capacities and capture channels showing the named distinctions; revision trigger is evidence a stage distinction cannot represent a real mechanism state. No falsifier invented for in-model results.
18. Changed statements: programme-level restatement — superseded index-based stage 1873 topic replaced by recovered-plan Phase J objective; label PARTIAL retained, no upgrade. Baseline 2026-12-19.
