# Overlap audit — Wave I power rebuild 1961–1968

Governing plan read full verbatim:
`FULL_PLAN_1961_2040_RECOVERED.md` (987 lines; Wave I table,
Part I definition/modes/taxonomy/mechanisms, required results
1–6 incl. non-transitivity, Part V reuse, Part VII closure and
negative tests). ROIE specification Section 12 (18 fields)
read. Items confirmed item-by-item in `README.md`.

## Exact reuse (imported, not redefined)

- 1813–1820 common (`InstitutionalAccessControlCommon`, via
  1845 import chain): `Actor`, `Institution`, `Asset`,
  `RuleVersion`, `Time`, canonical `farmer`/`registry`/`bank`/
  `verifierInst`/`herd`/`herdClaim`/`ruleV1`, theorems
  `canonical_claim_grounded`, `canonical_institutions_distinct`.
  No second Actor/Institution/Asset/RuleVersion anywhere in
  the wave (grep-verified at drafting).
- 1845 `AuthorityCapabilityMatrix1845`: `Power` (nine pipeline
  functions), `Controls`, `canonicalMatrix`, `ruleAuthority`,
  `witness_1845`, `canonical_matrix_coverage`. Formal authority
  (1964 `hasFormalAuthority`) is defined as matrix `Controls`
  — a bridge, not a second authority type.
- Within wave: each stage composes the previous headline by
  name (1968 `witness_1968` joins all seven earlier headlines).

## Not imported, and why (not counted as composition)

- `EvidenceRecord` (1814), `Credential` (1884/1897 — two
  definitions exist in drafts; neither chosen), `DecisionReceipt`
  (1910): no Wave I leg uses them; importing unused would
  overstate composition (ROIE field 11). Epistemic/verification
  domains are taxonomy entries here; their objects arrive in
  Wave III (1977–1984) and must bridge then.
- 1865–1872 wealth/influence (`ruleInfluence`,
  `politicalInfluence`, control resources): scalar influence
  indices, deliberately not identified with Wave I profiles;
  conversion (Wave VI) must bridge with loss audit.
- 1861–1864 viability sets: 1966 option lists are model indices
  bridged in prose only, not identified with viability kernels.
- 1953–1960: no `rebuild1953-1960` directory exists at drafting
  time (only `~/workspace/drafts-1953-1960` outside the rebuild
  tree); nothing imported from it. Main-repo types beyond the
  canonical path not imported: drafts compile against rebuild
  oleans only, per wave convention.
- Gate decisions (1818 `GateOutcome` etc.): institutional
  outcomes, not exercises; not identified with 1965
  `PowerExercise`.

## New objects, and why they are not duplicates

- 1961 `PowerObject`/`PowerObjectKind`: no earlier typed
  object-of-power ontology; payloads reuse canonical types.
- 1962 `Agent`/`AgentKind`: 1845 assigns powers to institutions
  only; no coalition/organisation agent existed. Ids inherited
  by embedding — not a second identity system.
- 1963 `PowerDomain` (16) / `DomainFamily` / `PowerMechanism`
  (12) / `PowerRelation`: Part V names `PowerRelation`; no
  earlier compiled module defines it. Name collision recorded:
  1845 `Power` ≠ `PowerDomain`; 1968 `domainOfPipelinePower`
  is an explicit bridge map, types never identified.
- 1964 `Capability`/`Endowment`: first separation of resource /
  capability / authority coordinates; authority coordinate
  bridged to 1845, not duplicated.
- 1965 `PowerExercise`/`isLatent`: latent-vs-exercised did not
  exist; distinct from gate outcomes and receipts.
- 1966 `PowerState`/`removedOptions`/`Influences`: baseline-
  relative effect and influence pairs; distinct from viability
  sets and scalar influence indices.
- 1967 `PowerMode`/`ModeProfile`: four modes, non-exclusive.
- 1968 `DomainProfile`/`Dominates`: inclusion partial order;
  explicitly no total-score function defined in the wave.

All PARTIAL conditional, counts 0/2/10 unchanged. Draft only:
no repo edit, push, merge, CI or publish.
