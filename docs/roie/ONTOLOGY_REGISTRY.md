# Ontology Registry - ROIE Workstream 1

> Status sync 2026-12-19: main is at `a707b8a` through Stage 1820
> (main CI run 50444603887 SUCCESS; manifest 1,668 modules / 15,179
> audited declarations / latest_stage 1820; counts 0 closed-conditional /
> 2 NEGATIVE-bounded / 10 PARTIAL; no tag, release or publish). Stages
> 1785-1820 are merged to main; the branch-state and frozen-1813/1814
> statements below are the historical record at preparation time and are
> superseded by this sync. Stages 1821-1880 (Phases B-J, all PARTIAL)
> are merged to main by fast-forward from `closure-phases-b-j`, with
> overlap audits in this directory; no tag, release, publish or Zenodo.

Status: registry v0.1, 2026-12-18 (Asia/Dhaka). Documentation/audit machinery
only. No new Lean stages, no merge, no publish. Stages 1813/1814 remain frozen
untracked drafts and are cited here only as planned/frozen, never as results.
Governing documents: `ROIE_SPECIFICATION.md` v1 (Sections 5–7, 9, 11, 12 and
Appendix A) and `~/workspace/proactivity/ROIE_NEXT_WORK_PLAN.md` Workstream 1.
Branch state this registry describes: stages 1785–1812 on
`owner-kappa-semantic-1791-1801`, remote head `3d24776`, gate CI 140 SUCCESS
both jobs, manifest 1,646 modules / 14,982 audited declarations /
latest_stage 1812, residual counts 0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL. Main remains v2.35 through stage 1784. Green CI certifies the
statements as stated; it does not certify that the definitions below are one
ontology.

## How to read this registry

- **Version identifiers are retrospective.** No module in the repository
  currently carries an ontology-version tag (specification Appendix A.2.3:
  "No registry, versioning scheme, entity-identity persistence rule or
  loss-audit format exists yet"). Identifiers of the form `OWN-1`, `SAV-2`
  below are assigned by this registry so coexistence can be named. They are
  not in the Lean source, and citing one does not retroactively version a
  theorem. Until tags are added to modules, a theorem's ontology version is
  whatever its own definitions say, read in place.
- **Definition type** uses the specification Section 1 taxonomy:
  stipulative / descriptive / operational / constitutive. Most Lean
  definitions below are stipulative inside the model and only become
  operational or constitutive if an institution adopts them - that adoption
  has not happened for any entry, and no entry may be read as if it had.
- **Validity** uses the four non-collapsible validities (Section 3):
  material / epistemic / institutional / normative. "Establishes" means the
  cited modules prove it inside their stated hypotheses. Everything else is
  supplied, assumed, or open, and is labelled so.
- **Translation status** uses Section 6: a translation is an explicit map
  with a loss audit. Juxtaposition, a shared name, coincident witness values,
  and prose citation are not translation. Where versions coexist with no
  such map, the entry is labelled **UNTRANSLATED COEXISTENCE - DEBT**.
  That label is the point of this registry: it is a debt register, not a
  smoothing-over.
- **Revision authority / contestation** distinguish two different things
  that share vocabulary: (a) contestation *modelled inside* a module
  (appeals, caps, quotas), and (b) authority to revise *the definition
  itself* under specification Section 9. For (b), the honest current state
  for every entry is the same and is stated once here rather than dressed
  up per entry: **no formalised Layer VI revision procedure exists**
  (Appendix A.2.4). In practice definitions are revised by Shehzad's
  instruction, executed by the single programme owner, checked by the audit
  system (witness / NEGATIVE / composition / hollow, zero errors, zero
  formal warnings, axiom audit) and by external review fix briefs.
  Affected parties in the modelled economy have no route to contest a
  definition, because there is no deployed institution; appeal routes below
  are modelled objects, not live remedies. Any future deployment must build
  the Section 9 procedure (proposal, evaluation, adoption, contestation,
  separation of authority, lock-in/capture) before claiming contestability
  of definitions. Per-entry notes add only what differs from this baseline.
- **Evidence caveat.** Several planning files in this folder
  (`PLAN_INSTITUTIONAL_ACCESS_1813_1880.md`, `PLAN_POWER_1961_2040.md`,
  `PLAN_PRIVACY_AI_1881_1960.md`, `ACCESS_GATES_1813_1820.md`,
  `POWER_ARCHITECTURE_1961_1970.md`, `ZK_VERIFICATION_1881_1890.md`) are
  one-line condensed indexes stating that a full chat governs. Planned
  appearances sourced only from those indexes or from the specification
  appendix are marked *(planned, index-sourced)* and are not verified
  against governing detail. Module citations were checked against
  `repo-feature/docs/stages/` notes at local head `104f479` (read-only);
  where a stage note and this registry disagree, the Lean statement governs.

## Debt summary

| # | Entry | Versions coexisting | Translation between them | Debt label |
|---|---|---|---|---|
| 1 | Ownership: title vs rights bundle | share coordinate; scalar rights bundle; ESC rights/obligations; control rights; legal title (absent) | None with loss audit | **UNTRANSLATED COEXISTENCE - DEBT** |
| 2 | Asset / collateral | capital stocks K, Kc; productive-asset scalar ledger; pledgeable collateral χ·land; ESC balance-sheet fill; claim encumbrance | Partial bridges only (1295 transports 301/1140); no asset-identity map | **UNTRANSLATED COEXISTENCE - DEBT** |
| 3 | Saving: beta / saveRate / amount / omega | four distinct objects (canonical) + legacy kappa conflation still in older modules | Canonical split defined; legacy migration incomplete, common-c impossibility proved | **PARTIALLY TRANSLATED - MIGRATION DEBT** |
| 4 | Viability (five notions) | OWRV kernel; Lean viability/TVC; Full Formula kernel/buffer; access-gate viability (planned); P9 viability difference (named, not located) | Bridges at scalar/interface level only; no identification theorem | **UNTRANSLATED COEXISTENCE - DEBT** |
| 5 | Contestability: cap / signature / power | share cap + earned floor; inert floorRule; appeal error-shrinkage; six-door score; entrenchment quota; empirical signature; power measures | None between cap, signature and power measures | **UNTRANSLATED COEXISTENCE - DEBT** |
| 6 | ESC schema appearances | core ESC 1060–1069; compute ESC; post-wage bridge; TEER reconciliation bridge; canonical escAssets fill; ZK finance (planned) | Bridge corollaries, not schema versioning; claim identity does not persist across appearances | **UNTRANSLATED COEXISTENCE - DEBT** |
| 7 | Eligibility / appeal | appeal error correction; recognition transitions; entry cover rule; access gates (planned, 1813/1814 frozen); ZK eligibility (planned) | None; ZK duplicates gate structure unless specified as Layer II evidence under Layer IV gates | **UNTRANSLATED COEXISTENCE - DEBT** |

No entry below is fully translated. That is the honest state the
specification's audit predicted; this registry makes it enumerable.

---

## Entry 1 - Ownership: title vs rights bundle

**Name:** ownership. **Context:** Lean economics programme (Layer V, with
Layer IV recognition mostly absent), TEER scalar stages, ESC rights layer.
**The core defect:** "ownership" names at least four different objects, and
the legally/institutionally load-bearing one - title recognised by an
institution, carrying a rights bundle - is the one not constructed.

| Version | Definition | Type | Where |
|---|---|---|---|
| `OWN-1` share coordinate | `x` on the simplex in dated state `(K, Kc, x)`; successor by issuance mixing `x' = ((Vminus+R)x + λa + (1-λ)S/n)/(Vminus+R+S)` (canonical semantics option 1); simplex preservation, equal-part floor, positivity iff issuance positive and `lam < 1` | Stipulative (model coordinate); would be constitutive only under an adopting institution, which does not exist | `ConstructiveDatedEconomy1803`, `JointMarketOwnershipBalance1810`, `GeneralOwnershipRights` (1744, PARTIAL bridge over `OwnershipShareMap.successor_simplex_floor`, `VotedOwnership.issue_simplex`) |
| `OWN-2` scalar rights bundle | `BundleLedger`, `bundleTotal`/`bundleSlack`: supplied rights shares in a bundle, slack over liability share; explicitly "no claim bundle shares must sum to one legally" | Stipulative scalar layer | `OwnershipRightsBundle` (1538, PARTIAL; headline composes `ControlRights.outside_loss`; joining to TEER state dynamics not done) |
| `OWN-3` ESC rights/obligations | Rights as the dual of obligations in a contract book: `duty_eq_right`, `no_recognition_no_duty` - no recognised event, no duty and hence no corresponding right | Constitutive *inside the ESC rule system* (recognition creates the right); stipulative as a model of any real institution | `RightsObligations` (1064, PROVED as stated), `EscPrimitives` (1060), `FinancingClaims` (1067: claims assignable, convertible to ownership units) |
| `OWN-4` control rights | Control as a separate quantity from shareholding, incl. outside-option loss; productive vs institutional vs constitutional power kept as separate fields (P9) | Descriptive intent, stipulative scalar formalisation | `ControlRights` (composed by 1538), `ClaimConversionPower` (1486, PARTIAL; `productive_not_institutional_NEGATIVE`) |
| `OWN-0` legal title | Title recognised by a named institution/jurisdiction, with registration, transfer, enforcement, encumbrance | Constitutive | **Absent.** No module constructs it. Stage 1744 states the kill criterion explicitly: control/transfer/enforcement rights as separate objects would need new supplied fields, so it stops at PARTIAL; stage 1554 leaves "encumbrance, collateral and enforcement beyond the waterfall numbers" OPEN |

**Validity.** Establishes: institutional-formal facts inside each version
(simplex dynamics for `OWN-1`, duty/right duality for `OWN-3`).
Does not establish: material existence of any owned entity (invariant 1 -
the share coordinate `x` has, per specification Section 4, "no material
entity, observation, recognition rule or rights bundle behind it unless
those are explicitly constructed"; several invariants are satisfied by
absence and must be labelled so), epistemic support for any holding, or
normative legitimacy of any distribution. `OWN-1` positivity/floor results
are not rights in the `OWN-3` sense and must not be quoted as such.

**Modules/alternatives.** Dependents include the whole dated-economy chain
1802–1812 (`OWN-1`), TEER stages 1517–1616 scalar layers (`OWN-2`), ESC
chain 1060–1069 and its bridges (`OWN-3`). Known alternatives considered in
the specification: ontology V1 individually owned livestock → V2 separated
identity/health/capacity/rights → V3 fractional/cooperative rights with
verified milestones (Section 5). None of V1–V3 is implemented; they are the
target shape, not versions in code.

**Translation status.** **UNTRANSLATED COEXISTENCE - DEBT.** No map
`OWN-1 → OWN-3` (share coordinate to recognised rights bundle) exists; no
map `OWN-2 → OWN-1` (bundle shares are supplied and not required to sum to
one, simplex shares must); `OWN-4` is linked to `OWN-2` only by a hypothesis
(`hlink`, whose dropping is the 1538 NEGATIVE), which is a supplied link,
not a translation. What would upgrade this: an explicit recognition rule
(Layer IV) deriving a `RightsBundle` from claims over a `MaterialEntity`,
with the share coordinate proved to be a projection of that bundle and a
loss audit naming what the projection drops (control, transfer,
enforcement, encumbrance).

**Revision authority / contestation.** Baseline (see header) plus: modelled
contestation of ownership concentration exists only as the contestability
cap (Entry 5), which constrains `OWN-1` shares and says nothing about
title. There is no modelled route by which a holder contests a title
record, because there is no title record.

## Entry 2 - Asset / collateral

**Name:** asset, collateral, financeable. **Context:** capital-stock
economics (Layer V), debt-regime comparison (1291–1316), TEER asset
ontology scalar stage, ESC balance sheet. **The core defect:** the
specification's canonical non-collapse - `RecognisedAsset(x)` does not imply
`Productive(x)`, `Productive(x)` does not imply `Financeable(x)` - is
respected in prose and in one NEGATIVE, but the three predicates live in
different modules over different objects, so the non-implications are
mostly not statable, let alone proved, in one place.

| Version | Definition | Type | Where |
|---|---|---|---|
| `AST-1` capital stocks | `K`, `Kc` as dated state coordinates; output from stocks (linear in 1803; Cobb–Douglas in 1811 juxtaposition, essential compute) | Stipulative; descriptive intent for productive capacity, unmeasured | `ConstructiveDatedEconomy1803`, `ProductionSavingDecision1811` (juxtaposition label: no identification theorem between the two production ontologies) |
| `AST-2` productive-asset ledger | `AssetLedger`, `totalAssetStock`/`assetSlack` over supplied stock totals by asset kind; "no claim stocks are measured or fungible across kinds" | Stipulative scalar layer | `ProductiveAssetOntology` (1518, PARTIAL; composes `ComputeAssetRegister.idle_degraded_bounds`; joining to TEER dynamics not done) |
| `AST-3` pledgeable collateral | Borrowing bound `χ · land`; zero land ⇒ zero admissible debt; allocation by pledgeable wealth, not return (`collateral_not_productivity` NEGATIVE); R0 profit-sharing clearing needs no collateral but is still bounded by aggregate saving (`r0_access_not_free`) | Operational inside the debt-regime model (threshold rule); constitutive only under an adopting lender | `CollateralConstraint` (1295, PARTIAL; transports Stage 301 `collateral_necessary` and Stage 1140 `financeable_iff`), `DebtContractPrimitive` (1291), `ComparativeStaticsCollateral` (1310) |
| `AST-4` ESC balance-sheet assets | `escAssets = escLiabilities = K + Kc` as a *filled field* in the dated→canonical translation; `esc_assets_eq`, `esc_balanced` proved of the fill | Stipulative fill, not a recognition outcome | Canonical identification audit (`AUDIT_CANONICAL_LEGS.md`); see Entry 6 |
| `AST-5` encumbered claim | Claim priority waterfall over resources; senior/junior payment | Operational arithmetic; encumbrance/enforcement OPEN | `ClaimPriorityAndAssetEncumbrance` (1554, PARTIAL bridge over `CreditorPriority.absolute_priority`) |

**Validity.** Establishes: institutional-formal bounds (`AST-3` borrowing
bound, waterfall arithmetic). Does not establish: material existence or
condition of any asset (invariants 1–2: recognised collateral need not be
productive; classification as healthy does not make an animal healthy),
epistemic adequacy of any valuation, or normative legitimacy of
collateral-based exclusion - 1295's NEGATIVE shows the exclusion mechanism,
it does not judge it. Material validity for real productive assets is
unestablished programme-wide (Appendix A.2.1: no programme observes a real
productive asset, firm, household or claim).

**Modules/alternatives.** The specification's bank / veterinary / farmer /
insurer ontologies of the same animal (Section 4) are the alternative-
ontology template; none is implemented. `MaterialEntity` / `MaterialState` /
`Observation` / `EvidenceRecord` separation (Section 4 canonical objects)
does not exist as shared Lean types (Appendix A.2.3, Section 13 known gaps).

**Translation status.** **UNTRANSLATED COEXISTENCE - DEBT.** Partial bridges
exist inside `AST-3`'s own lineage (301→1295, 1140→1295) and are genuine
composition. But there is no asset-identity map between `AST-1` stocks,
`AST-2` kind totals, `AST-3` land, and `AST-4` filled balance-sheet fields;
`AST-4` in particular is a translation *fill*, and its balance identity is
proved of the fill, not derived from recognised claims - quoting
`esc_balanced` as ESC soundness would be exactly the claim-asset collapse
the appendix warns against. Upgrade path: entity-identity persistence rule
plus recognition rule deriving financeable status from evidence over a
material entity, with `Productive`, `Recognised`, `Financeable` as three
predicates in one module so the non-implications become provable NEGATIVEs
rather than prose.

**Revision authority / contestation.** Baseline, plus: no modelled appeal
against a collateral classification or valuation exists in any cited module
(contrast Entry 7's appeal-error model, which is about decisions generally,
not asset classification). Who sets `χ`, eligibility of asset kinds, and
haircuts is supplied parameter choice, not governed process.

## Entry 3 - Saving: beta / saveRate / amount / omega

**Name:** saving. **Context:** household optimisation and issuance in the
dated economy; the one entry where the programme already did the
disambiguation work, after conflation produced a proved impossibility.
Canonical statement: `CANONICAL_SEMANTICS_OPTION1.md` and
`GOVERNING_SPEC_KAPPA_SEMANTIC.md`.

| Version | Definition | Type | Where |
|---|---|---|---|
| `SAV-β` patience | `beta_i` primitive, supplied; preference parameter, not a behaviour | Stipulative primitive (descriptive intent unmeasured) | Primitives of 1802/1803 chain; audit points 1257, 1630, 1668, 1178, 1183, 1770 named in governing spec |
| `SAV-s` saveRate | `s_i,t` derived from household objective/budget; `beta/(1+beta)` is the log-regime special case only, not universal | Operational (derived quantity inside model) | `RestatedCanonicalSemantics1802`, `ConstructiveDatedEconomy1803` (witness saveRate 1/3), composing Stage 1786 log optimum; `GovernmentPolicyConditioned1812` re-derives on disposable income |
| `SAV-a` saved amount | `a_i,t = s_i,t · y_i,t` cash amount; aggregate `S = Σa` | Operational | 1803 (`savingAmount`, `aggregateSaving`, witness S = 3/4); goods `I = S + R`, claim price `ph = S/(S+R)` in positive regime |
| `SAV-ω` allocation weight | `omega_i,t = a_i,t / S`, defined only for `S > 0`; at zero aggregate saving omega weights sum to zero, not one, and omega is not an allocation rule there (1805 NEGATIVE); omega is not the entire post-issuance transition | Operational, partial (undefined at zero total; no div0 convention may silently extend it) | 1803, `FirmEntryContestability1805`, successor mixing in 1805/1810 |
| `SAV-κ` legacy kappa (deprecated) | `kappaS` conflating consumption share, issuance share and save step; common-`c` form `kappa = c·beta` jointly with `kappa = beta/(1+beta)` forces all beta equal - heterogeneous witness beta = 1/2, 1/4 gives s = 1/3, 1/5, ratios 2/3, 4/5; homogeneous normalisation `kappa_norm = n·beta/(1+beta)` | Stipulative, **semantically defective**; retained only as obstruction/NEGATIVE object | Legacy canonical tuple and `s_eq` leg; `JointMarketOwnershipBalance1810` headline is an iff against legacy `s_eq`, which fails at the restated witness; 1811: legacy `s_eq` is not parameter-fitted (specification Section 10.3 prohibition) |

**Validity.** Establishes: epistemic-formal derivation chain β → s → a → ω
inside the log regime and stated domains. Does not establish: material
saving behaviour of any household, that log utility describes anyone, or
normative claims about required saving. Supplied-vs-derived audit: β and
income components are supplied/primitive; s, a, S, ω, ph are derived
functions in 1803, never supplied outcomes - this is the model the other
entries should copy.

**Modules/alternatives.** Canonical chain 1802–1812 uses the split
consistently (`saveRate` appears in 1802–1810, 1812). Alternatives: CRRA
saving share (1178), no-borrowing rate (1183), beta/CRRA weights (1257),
identification-scale uses (1630/1668), imposed `beta/(1+beta)` (1770) -
each must be assigned its distinct object before any kappa replacement,
per the governing spec's canonical gate. Aggregate-saving derivations
1631/1670 predate the split and need re-audit against it.

**Translation status.** **PARTIALLY TRANSLATED - MIGRATION DEBT.** The
canonical split is defined and the impossibility of the legacy conflation
is proved, which is more than any other entry has. But migration is
incomplete: legacy modules still carry `SAV-κ`, downstream cone re-audit
(1770–1779, 1630, 1668, 1257, 1318) is required before sector work per the
governing spec, and no loss audit records theorem-by-theorem disposition
(Section 11: preserved / preserved under added hypotheses / false / open)
for results stated in kappa terms. Until that disposition table exists,
kappa-era theorems must be quoted as results about `SAV-κ`, never re-read
as `SAV-s` results.

**Revision authority / contestation.** Baseline, plus a worked precedent:
this entry is the specification Section 7.2 example ("renaming a concept to
a new economic meaning is a semantic revision; old name, new meaning,
downstream re-audit"). The revision was driven by a proved impossibility,
not by affected-party contestation - appropriate for a modelling error,
not a template for constitutive definitions.


## Entry 4 - Viability: five notions

**Name:** viability / kernel / buffer / TVC. **Context:** OWRV (Layer VII/I),
Lean economics (Layer V), Full Formula (Layer VII), planned access gates
(Layer IV/VI), P9 governance (Layer VI). Specification Appendix A.3:
"Five viability notions … need one semantic version with named variants."
That semantic version does not exist; this entry names the variants so the
debt is enumerable. A sixth, normative-institutional notion
(`K_institutional = K_operational ∩ K_contestable ∩ K_private ∩
K_verifiable`, specification Section 9) is specified in prose and
formalised nowhere; it must not be quoted as if any module below proved a
conjunct of it.

| Version | Definition | Type | Where |
|---|---|---|---|
| `VIA-1` OWRV kernel | Viability kernel of a system under changing conditions; upkeep sustainability (`sustainable_iff`, `obsolete_unsustainable`) | Stipulative formal; descriptive claim about real systems untested | OWRV library (pinned dependency; audit exact, consolidation stopped); reached from econ programme only via `OWRVUpkeepBridge` (1139) - "the library is never imported directly" (1275 note). Upstream ports inside OWRV must not be claimed as original OWRV contributions |
| `VIA-2` Lean viability / TVC | Dated-economy viable state (nonnegative K, Kc, ownership simplex) with viable successor under named restrictions; path viability by induction given nondegeneracy at every date; kernel invariant/maximal under time-homogeneous primitives; boundedness and discounted-shadow TVC are *separate* - neither implies the other (1806 NEGATIVE pair), each recovered only under named extra restriction (contraction q, or β<1 plus supplied shadow-ratio bound) | Stipulative; TVC is an optimality boundary condition, not a survival predicate | `ViabilityTVCStrong1806` (PARTIAL), `ViabilityForever` (1275, PARTIAL: cumulative criterion, reserve = supremum prefix deficit, `InfiniteKernel`; budget/paths/floor/clearing supplied), `WholeDomainSuccessorClosure` (1324: `SuccessorViabilityKernel` as greatest fixed point / union of good sets, maximal, `mem_kernel_iff_path`; whole-domain closure false), compute viability 1156/1204/1246 |
| `VIA-3` Full Formula kernel/buffer | `S0 ∈ V∞ = ⋂n Vn`, `Vn+1 = Vn ∩ Pre(Vn)` for `S_{t+1} = T(S_t, Γ(S_t))`; kernel margins / weakest margin; buffer distance to boundary | Stipulative skeleton; PARTIAL as science (ultimate predictive test not passed) | `ViabilityKernelNonempty` (1470, PARTIAL bridge over 1324 kernel - note it *imports* `VIA-2`'s kernel, so 1470 is not independent evidence for `VIA-3`), `UnifiedReproductiveViabilitySet` (1587, PARTIAL bridge over `FiniteHorizonEndogenousExistence.kernelAt_mono`), TEER reproductive viability 1589/1590/1596/1601/1602 |
| `VIA-4` access-gate viability *(Phase G, PARTIAL)* | Institutional viability theorem for gate systems: legitimate functions continue while decisions remain contestable/correctable | Constitutive intent | Stages 1861-1864 (`InstitutionalViabilitySet1861`, `InstitutionalViabilityPreservation1862`, `ContestabilityAccessPreservation1863`, `InstitutionalAccessCapstone1864`, all PARTIAL, feature branch `closure-phases-b-j`) over Stage 1820 on main. K_I preservation is proved in-model under named conditions; material/epistemic validity and amendment legitimacy remain OPEN, so this is not a realised institutional viability claim. |
| `VIA-5` P9 viability difference *(named, not located)* | Named in specification Appendix A.3 as a fifth notion; no module defining a "viability difference" was located in `repo-feature/docs/stages/` during this registry's inspection. Nearest located objects: claim-conversion power gaps (1486: `institutionalGap`, `constitutionalGap`) and contestability cap preservation under enforcement (Entry 5) - neither is stated as a viability difference | Unknown until located | **OPEN - registry defect to resolve:** either cite the defining module/stage or withdraw the fifth notion from the appendix list under specification Section 9.7 revision |

**Validity.** Establishes: epistemic-formal kernel characterisations inside
each version (maximality, path membership, cumulative criteria, TVC
separation NEGATIVEs). Does not establish: material survival of any real
system, whose viability counts (a Layer III/VI choice OWRV alone cannot
make), or that viable = desirable (viability-to-goodness collapse,
Appendix A.1). Boundedness, TVC, kernel membership and buffer size are
four predicates; 1806 proves two of the non-implications and the rest must
not be assumed.

**Modules/alternatives.** Alternatives are the five versions themselves.
Every viability claim must cite state ontology, Gamma version and horizon
(Appendix A.1 OWRV row); currently none does, because no version tags exist.

**Translation status.** **UNTRANSLATED COEXISTENCE - DEBT.** Existing
connections are bridges that import one version's kernel into another's
prose (1470 imports 1324; 1587 imports finite-horizon kernel monotonicity;
1275 composes compute viability and the OWRV upkeep bridge). A bridge
corollary is composition, not identification: no theorem identifies
`VIA-1`'s kernel with `VIA-2`'s successor-closed set or `VIA-3`'s `V∞`
under a stated state/Gamma translation, and coincident witness values
would not identify them either (invariant 5). `VIA-4` and `VIA-5` cannot
be translated because they do not yet exist as definitions. Upgrade path:
one semantic version with named variants (per Appendix A.3), each variant
stating state space, transition, horizon, and which of
boundedness/TVC/buffer/contestability it includes, plus pairwise
identification theorems or NEGATIVEs where identification fails.

**Revision authority / contestation.** Baseline, plus: viability definitions
decide whose continuation counts as success; that is a normative choice
currently made by the modeller and supplied in hypotheses (domain, floors,
margins). No modelled mechanism lets a system member contest the viability
criterion itself. `K_contestable` (Section 9) is precisely the missing
conjunct.

## Entry 5 - Contestability: cap / signature / power

**Name:** contestability. **Context:** governance/P9 (Layer VI/IV/V),
Full Formula ledger framework, empirical studies (Layers I/II), planned
power architecture (1961–2040). **The core defect:** one word covers a
share cap, an appeal-effectiveness factor, a door score, a quota interval,
an empirical signature and a family of power measures. Appendix A.3:
"Plan translation before richer measures supersede the cap." No such plan
exists yet; this entry is the inventory it must start from.

| Version | Definition | Type | Where |
|---|---|---|---|
| `CON-1` share cap / earned floor | Successor share `x ≤ 1 − φ`; earned floor `earnedFloor = (1−λ)(1−1/n)·S/(legacyBase+S) > 0` under lam<1, ≥2 holders, S>0; uniform floor only under uniform issuance intensity `ρ·legacyBase ≤ S` (added hypothesis, not derived; 1808 derives intensity from named uniform bounds smin/B). NEGATIVEs: one-holder share 1 violates floor 1/8 (1801); witness successor 9/10 > 7/8, earned floor only 3/40 (1805); tiny issuance S=1 vs legacy 99 leaves 199/200 even at λ=0 (1805) | Operational inside model (invariant bound); constitutive only under enforcing institution | `EntryContestabilityStrong1801`, `FirmEntryContestability1805`, `FirmContestability1808` (`uniform_floor_of_bounds`), `JointMarketOwnershipBalance1810` (earned-floor bound in headline), canonical semantics: "contestability cap x≤1−phi invariant uniform inf condition mechanism" |
| `CON-1i` inert floorRule | `Policy.floorRule` declared field used in no definition; `floorRule_inert_NEGATIVE` proves changing it changes no disposable income, saving, consumption, tax revenue, public balance or successor | **Declared but not operational** - specification Section 7.5 violation if undisclosed; now disclosed in stage note | `GovernmentPolicyConditioned1812` (PARTIAL). Template case for Workstream 3's inert-parameter ledger |
| `CON-2` appeal error-shrinkage | Contested error = pre-contest error × appeal-effect factor; contest gain; ineffective-appeal NEGATIVE (factor 1 repairs nothing, factor 2 worsens) | Operational scalar accounting; factor supplied, not derived from an appeal process (1550 OPEN) | `ContestabilityKernel` (1477, PARTIAL, composes `AppealsCorrection.appeal_helps`), `RecognitionErrorAndContestation` (1550, PARTIAL bridge; same scalar objects, second appearance) |
| `CON-3` six-door score | Supplied scores for recognise, finance, allocate, transfer, enforce, contestability; six-door total and weakest-door bound | Stipulative scoring; "no claim that the six scores measure a real ledger" | `LedgerContestability` (1510, PARTIAL bridge) |
| `CON-4` entrenchment quota interval | Maintained share floor f + fixed quota q ∈ [1−f, 1): eventual constancy under decisive-coalition adoption, unanimous challenger still decisive, no all-but-one or singleton coalition decisive; floor maintenance supplied, not derived from saving/issuance/ownership dynamics | Operational inside voting model | `ContestabilityEquilibriumBoundary` (1659, PARTIAL bridge over `Entrenchment.entrenchment_headline` 1289 + `VotingPower.decisive_mono`); `BallotRetainedContestability` (1776) |
| `CON-5` empirical signature | Contestability as a retained signature in simulation studies 1–100 and real-data studies 101–106; dedicated measurement work under `~/workspace/empirical-design/real-measurement/better-data/contestability/` (bridge validation, gate1 plan/report) | Operational (measurement definition); descriptive claim bounded to measured systems | Empirical programme - **stopped** until Shehzad resumes it. Standing discipline: memory-benefit and reflexive-positive-feedback-benefit claims are withdrawn and stay withdrawn; the dwell×memory prediction was falsified as registered. Same name in simulation and real data is a different ontology until translation is registered (Appendix A.1) |
| `CON-6` power measures | Normalised institutional power measure (actor weight / total, threshold gap; "no claim normalised weight is realised political power"); productive/institutional/constitutional levels with conversion gaps; planned 16-domain taxonomy *(planned, index-sourced)* | Stipulative scalar; taxonomy is an initial analytical map, not natural kinds (Section 5.4) | `InstitutionalPowerMeasure` (1488, PARTIAL), `ClaimConversionPower` (1486, PARTIAL), `OwnershipPowerAndInfluence` (1582); planned power stages 1961–2040 |

**Validity.** Establishes: institutional-formal cap preservation *given*
enforcement and intensity hypotheses (`CON-1`), error arithmetic given a
supplied factor (`CON-2`), quota-interval decisiveness (`CON-4`), bounded
material/epistemic signature claims inside measured systems only
(`CON-5`). Does not establish: legitimacy of any cap level φ, actual power
dispersion, real gatekeeper facts, or that a cap on `OWN-1` shares is
contestability of definitions (Layer VI) - cap-contestability collapse and
enforcement-oracle collapse are the named risks (Appendix A.1). `CON-1i`
establishes the opposite of an effect and must be cited whenever 1812's
policy vector is described.

**Modules/alternatives.** See table. Note `CON-2` appears twice (1477,
1550) with the same scalar definitions - duplicate appearance, bridge
labelled, count evidence once. `CON-1` and `CON-4` both constrain
concentration but over different objects (successor shares vs decisive
coalitions) with no connecting theorem.

**Translation status.** **UNTRANSLATED COEXISTENCE - DEBT.** No map from
cap φ (`CON-1`) to appeal factor (`CON-2`), door score (`CON-3`), quota
interval (`CON-4`), empirical signature (`CON-5`) or power measure
(`CON-6`); no theorem that satisfying the cap implies any of the others,
and 1805's NEGATIVEs show the cap itself is not earned without intensity
hypotheses. Before richer power measures supersede the cap, a translation
with loss audit must state what φ preserved that the measure drops (a
hard invariant bound) and vice versa (distribution/conversion structure).
Empirical `CON-5` additionally requires operational-definition versioning:
simulation contestability and measured contestability are different
versions until a bridge validation (the real-measurement contestability
work) is registered as a translation object with its loss audit.

**Revision authority / contestation.** Baseline, plus the sharpest
self-reference in the registry: contestability *of the contestability
definition* - who sets φ, the quota, the door weights, the power taxonomy,
and who can appeal those choices - is modelled nowhere. `CON-2` models
appealing a *decision*; nothing models appealing the *rule*. Section 9.4
applies: an appeal that cannot change anything is not meaningful
contestability, and a cap whose level cannot be challenged is a supplied
parameter, not yet a governance mechanism.

## Entry 6 - ESC schema appearances

**Name:** ESC (event–state–contract) schema. **Context:** Layer IV
institutional constitution, appearing in core Lean, compute finance,
post-wage, TEER and planned ZK finance. Appendix A.3: "ESC appears in core
Lean, post-wage and ZK finance stages. One ESC schema version governs all
three." Currently none governs; each appearance restates or bridges.
Contract-schema versioning must be independent of economic-ontology
versioning, with claim identity persisting across versions (Appendix A.1)
- neither exists.

| Version | Definition | Type | Where |
|---|---|---|---|
| `ESC-1` core primitives | Contract fires on recognised event of trigger kind, creates one obligation per firing; recognition as transition system adding one admitted new event id per step (monotone, no liveness claimed); obligation book with duty=right duality; claims assignable/convertible, priority waterfall, loss conservation, par trilemma | Constitutive inside ESC rules; stipulative as model of real institutions | `EscPrimitives` (1060, PROVED as stated), `EventHistory` (1061), `EvidenceAdmission` (1062), `RecognitionTransitions` (1063, PROVED), `RightsObligations` (1064, PROVED), `ContractFormation` (1065), `ContractLifecycle` (1066), `FinancingClaims` (1067, PROVED), `DisputeFinality` (1068), `EscTransition` (1069) |
| `ESC-2` compute-finance ESC | Dated ledger, evidence quality, appeals, audit budget, attestation floor, contingent rights, escrow/reserve/waterfall, replayable settlement, financeability haircut, assembled into restricted equilibrium over supplied rules/prices/parameters | Operational assembly; PARTIAL | Stages 1217–1226 (`ESCDerivedComputeFinanceEquilibrium` 1226, PARTIAL: "accounting assembly over supplied numbers and assumed identity"), `ESCBookBudgetDynamics` (1252), `ESCIntegratedSettlementEquilibrium` (1346, source of 1456 bridge) |
| `ESC-3` post-wage appearance | Bridge corollary of `ESCIntegratedSettlementEquilibrium.package_funding_identity`; duplicate scalar content removed | Interface, not a schema | `PostWageESCSettlementEquilibrium` (1456, PARTIAL bridge; supplied = exactly the source theorem's hypotheses) |
| `ESC-4` TEER reconciliation appearance | Bridge corollary of `RecognisedReceipts.receipts_telescope`; derivation of the book from ESC settlement in canonical state OPEN | Interface, not a schema | `ESCClaimReconciliation` (1556, PARTIAL bridge) |
| `ESC-5` canonical balance-sheet fill | `escAssets = escLiabilities = K + Kc` filled in dated→canonical translation; balance proved of the fill (see `AST-4`) | Stipulative fill | Canonical identification 1793 / `AUDIT_CANONICAL_LEGS.md`; 1810 headline: "esc identification iff esc legacy timing" |
| `ESC-6` ZK-finance ESC *(planned, index-sourced)* | ESC finance under verifiable credentials/proofs, planned stages 1953–1960 | Constitutive intent | Planned only. Proof of computation is not data truth (invariant 3) applies to every event admitted under this appearance |

**Validity.** Establishes: institutional validity of claim lifecycle under
ESC rules as stated (`ESC-1` core is the strongest proved layer in this
registry). Does not establish: material existence/condition of any
underlying asset (claim-asset collapse), truth of triggering events
(event-oracle collapse - recognition transitions admit ids, they do not
verify the world), or normative validity of interest-free finance.
1812 explicitly does not claim ESC recognition dynamics; 1811/1810 do not
derive ESC state from the dated economy.

**Modules/alternatives.** Alternatives are the appearances themselves.
Overlap risk (Appendix A.3): Lean economics, ESC, TEER and governance/P9
are substantially the same stages viewed four ways - count evidence once,
label the view. `ESC-3`/`ESC-4` are already reduced to bridges for exactly
this reason; `ESC-2` and `ESC-5` are not.

**Translation status.** **UNTRANSLATED COEXISTENCE - DEBT.** Bridges
(`ESC-3`, `ESC-4`) compose a named source theorem, which is honest
composition but not schema translation: no schema version identifier, no
claim-identity persistence rule across appearances, no statement of which
`ESC-1` theorems survive in `ESC-2`'s supplied-parameter assembly or
`ESC-5`'s fill. `ESC-5` is the dangerous one: a filled balance identity
can be misread as derived ESC soundness. Upgrade path: one versioned ESC
schema (event, evidence, recognition rule, contract, obligation, claim,
settlement - each with version), appearances declared as instantiations
with loss audits, and grandfathering semantics for claims recognised
under an old schema version (Section 9.3).

**Revision authority / contestation.** Baseline, plus: dispute/appeal
inside ESC exists (`DisputeFinality` 1068, Entry 7), but authority to
revise trigger kinds, admission rules or waterfall priority - and
separation between who records events, who recognises them, and who
benefits - is supplied structure, not governed process. Capture migrating
to credential issuers / verification infrastructure (Section 9.6) is the
named risk for `ESC-6`.

## Entry 7 - Eligibility / appeal

**Name:** eligibility, appeal, correction. **Context:** evidence/appeals
layer (1050–1059), ESC recognition (1062–1063), entry rule in dated
economy (1805), access gates 1813-1872 (Phases A-I) and planned ZK eligibility
1881–1960. **The core defect:** appeal exists as error arithmetic,
eligibility exists as scattered threshold rules, and the decision-trace
object the specification requires (invariant 4: outcome, reasons, evidence
used, rule version, procedural requirements, appeal route) exists nowhere.

| Version | Definition | Type | Where |
|---|---|---|---|
| `ELI-1` appeal error correction | First decision wrong w.p. e₁; appeal corrects except w.p. e₂; k rounds leave e₁e₂ᵏ → 0. Boundary stated in note: does not show witnesses truthful; appeal costs/delays and whether appeals are brought not claimed | Operational probabilistic model; parameters supplied | `AppealsCorrection` (1056, PROVED as stated; built on dispute stages 413/793/1068), reused by `CON-2` (1477/1550) |
| `ELI-2` recognition admission | Evidence admission + recognition transitions: only admitted ids recognised, recognition only grows, no liveness (admitted ⇏ eventually recognised) | Constitutive inside rule system | `EvidenceAdmission` (1062), `RecognitionTransitions` (1063), evidence economy 1050–1059 (audit, attestation, reputation) |
| `ELI-3` entry cover eligibility | `active j ↔ 0 < capacity j ∧ entryCost j ≤ claimPrice · sectorTech j`, exact; complementary slackness conditional, fails both directions in NEGATIVEs (positive allocation to inactive sector; active sector with zero allocation) | Operational threshold rule; allocation is capacity-proportional independently of activity | `FirmEntryContestability1805`; entry NEGATIVE pair in 1801 (capacity-positive sector active although entry cost exceeds cover; zero-capacity sector inactive although cost 0 satisfies rule) |
| `ELI-4` access gates *(Phases A-I, PARTIAL)* | Recognition evidence, modular gates, classification, multiple gates, appeal, separation of authority, feedback, institutional viability; reuse ESC governance/P9 | Constitutive intent | Stages 1813-1820 on main (`a707b8a`); Stages 1821-1872 (modular gates, gate networks, appeal, authority separation, feedback, institutional viability, control resources, endogenous rule-making) on feature branch `closure-phases-b-j`, all PARTIAL with overlap audits `OVERLAP_AUDIT_1821_1828.md` to `OVERLAP_AUDIT_1869_1872.md` in this directory. The superseded index-based drafts are not results and are not cited as stages. |
| `ELI-5` ZK eligibility *(planned, index-sourced)* | Credential-based eligibility with selective disclosure, revocation, privacy gates; appeal capstone | Operational/constitutive intent | Planned 1881–1960 (credentials 1881–1888, eligibility 1897–1904, gates 1905–1912). Appendix A.3 duplication risk: "ZK eligibility/appeal duplicates access-gate structure. Specify ZK as Layer II evidence under Layer IV gates, once." That specification decision is Workstream 4, not yet recorded |

**Validity.** Establishes: epistemic-formal error shrinkage given supplied
error probabilities (`ELI-1`), institutional-formal admission monotonicity
(`ELI-2`), exact threshold characterisation (`ELI-3`). Does not establish:
material truth of evidence (invariant 3), that eligible = deserving or
that criteria are legitimate (normative validity absent programme-wide),
or population statistics from gate statistics (Appendix A.1: gate
statistics are not population statistics - the excluded are not in the
denominator).

**Modules/alternatives.** Scattered eligibility predicates also appear in
`InstitutionalEconomicEvidenceDataset` (1409), `ProductiveFinanceTransitionPilots`
(1415), `MeasurementDataBridge` (1736), `ZakatLevyCoordinate` (1768) -
each a local threshold, none registered against a common eligibility
schema. That scatter is itself debt: four more unversioned eligibility
definitions beyond the table.

**Translation status.** **UNTRANSLATED COEXISTENCE - DEBT.** No map between
appeal-as-error-shrinkage (`ELI-1`), admission (`ELI-2`), entry cover
(`ELI-3`), the access-gate system (`ELI-4`, Stages 1813-1872 PARTIAL),
and the planned ZK system (`ELI-5`). The Stage 1818 six-component
decision trace now exists in-model; recognition-rule and classification
versions travel as rule-version fields in Phases B/F, but no translation
map between `ELI-1`-`ELI-3` and `ELI-4` is proved, and `ELI-5` must still
be specified as Layer II evidence under Layer IV gates before it is
built. The debt label therefore stands until those maps exist.

**Revision authority / contestation.** Baseline, plus: `ELI-1` models
correcting a wrong decision under fixed rules; nothing models contesting
the eligibility criteria, the evidence standard, or the classification
itself, and no remedy that can reverse/remand with reasons exists as an
object. Separation of observation/recording/verification/recognition/
authorisation/enforcement/audit/appeal/amendment (Section 9.5) is planned
(1818, index-sourced) and formalised nowhere; nominal separation must not
be read as effective independence.

---

## Registry maintenance rules

1. **Adding an entry or version** requires: name, version identifier,
   context, definition type, validity established vs supplied/open,
   modules depending on it (by name), known alternatives, translation
   status to each alternative, revision authority and contestation route.
   An entry missing a field is a draft, whatever its prose quality
   (mirrors specification Section 12).
2. **Changing a definition** is a semantic revision (Sections 7.2, 11):
   old version retained, new version added, changed statements listed
   old/new, theorem dispositions recorded (preserved / preserved under
   added hypotheses / false with counterexample / open), downstream cone
   re-audited. Silent editing of a version row is prohibited; corrections
   to this registry's *descriptions* are listed in the changelog below.
3. **Upgrading a debt label** requires the translation object itself -
   explicit map plus Section 6 loss audit (preserved/merged/split/dropped/
   invented; distributional/temporal/relational loss named; surviving
   theorems proved or OPEN) - not a decision to stop worrying. Juxtaposition
   relabelled as translation is a registry falsification.
4. **Counting:** where the same stages are viewed as economics / ESC /
   TEER / governance (Appendix A.3), evidence is counted once and the view
   labelled. Duplicate appearances (`CON-2` twice, ESC bridges) do not
   multiply support.
5. **Planned/frozen material** (ZK, power, and any stage beyond the
   integrated frontier) is registered as planned with its evidence
   caveat, never as results. Access gates 1813-1820 are on main and
   1821-1872 are PARTIAL on the feature branch (status sync above);
   this registry creates no stages.
6. **Known registry defects at v0.1:** `VIA-5` (P9 viability difference)
   named in the specification appendix but not located in modules;
   planned appearances sourced from one-line condensed indexes whose
   governing chats were not re-read for this registry; module dependency
   lists are representative, not exhaustive reverse-dependency closures
   (generating those from the manifest/import graph is the natural
   mechanical upgrade); version identifiers are retrospective and not yet
   tagged in Lean source.

## Changelog

- v0.1 (2026-12-18): initial registry. Seven seed entries from Workstream 1
  of the ROIE next work plan: ownership title/rights, asset/collateral,
  saving beta/saveRate/amount/omega, five viability notions,
  contestability cap/signature/power, ESC schema appearances,
  eligibility/appeal. Six entries labelled UNTRANSLATED COEXISTENCE - DEBT;
  saving labelled PARTIALLY TRANSLATED - MIGRATION DEBT. No Lean source,
  stage, branch, merge or publish changed by this file.
