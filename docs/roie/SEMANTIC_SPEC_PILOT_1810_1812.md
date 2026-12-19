# Semantic-specification pilot - Stages 1810–1812 (Workstream 2)

> Status sync 2026-12-19: main is at `a707b8a` through Stage 1820
> (main CI run 50444603887 SUCCESS; manifest 1,668 modules / 15,179
> audited declarations / latest_stage 1820; counts 0 closed-conditional /
> 2 NEGATIVE-bounded / 10 PARTIAL; no tag, release or publish). Stages
> 1785-1820 are merged to main; the branch-state and frozen-1813/1814
> statements below are the historical record at preparation time and are
> superseded by this sync. Stages 1821-1880 (Phases B-J, all PARTIAL)
> are merged to main by fast-forward from `closure-phases-b-j`, with
> overlap audits in this directory; no tag, release, publish or Zenodo.

Prepared 2026-12-18 Dhaka, under `workspace/proactivity/ROIE_NEXT_WORK_PLAN.md`
Workstream 2 and the mandatory template in
`workspace/residual-1785/ROIE_SPECIFICATION.md` §12 (specification v1,
revisable). Sources read in full for this pilot: ROIE specification §12
(with §§2–11 for layer, validity, invariant and translation vocabulary),
the proactivity plan, and the stage notes and Lean modules in
`repo-feature` for Stages 1810, 1811 and 1812, plus the load-bearing
upstream definitions those modules import (Stage 1803 dated primitives,
state, output/income/saving/claim-price/successor; Stage 1807
`RestatedStrongTarget`; Stage 1167 Cobb–Douglas `Y` and factor prices).

Scope discipline: this document is documentation/audit machinery only.
No repository Lean or stage note was edited, so no CI evidence is
invalidated. No new stages, no merge, no publish. Stages 1813/1814
remain frozen. Residual counts are unchanged throughout: 0
closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL. All three stages
remain PARTIAL; nothing in this pilot upgrades any label. Branch state
as recorded in the plan: stages 1785–1812 at remote head `3d24776`,
gate CI 140 SUCCESS both jobs, manifest 1,646 modules / 14,982 audited
declarations / latest_stage 1812.

Method note: each spec below uses the sixteen §12 template fields, in
template order, filled from the Lean as written - not from the stage
title, the note's summary, or the intended economics. Where a field
cannot be filled honestly, the spec says so in place and the failure is
collected in the template-defects section at the end, per the plan's
done-when condition. One discrepancy found before starting: the
proactivity plan's Workstream 2 paragraph abbreviates the template to
eleven fields, omitting ROIE layers, Witness, NEGATIVE, Composition
and Changed statements. This pilot follows §12 (all sixteen fields),
since §12 is the mandatory text and the omitted five are exactly where
these stages' limitations live.

A cross-cutting honesty point that applies to all three specs: none of
these modules carries an ontology-version identifier, a jurisdiction,
an observation/evidence layer, or a revision/appeal mechanism. They
were built before ROIE was adopted and repaired with ROIE boundary
notes afterwards. The specs therefore record those absences as
absences; inventing version tags or appeal routes retrospectively
would itself violate the specification (§5, §9).

---

## Stage 1810 - `JointMarketOwnershipBalance1810`

### Semantic specification

- Phenomenon: Whether the Stage 1803 constructive dated economy, the
  Stage 1804 canonical bridge, the Stage 1805 sector/contestability
  results, the Stage 1807 restated Strong target and the Stage 1809
  ballot identities can be put on one genuine successor path in the
  Stage 1803 types, with successor ownership shares remaining a
  simplex along that path and the claim price uniquely determined by
  its clearing equation. It is a phenomenon inside the model -
  coherence of representations along a derived path - not an observed
  market. Despite the module name, no goods-price formation, labour or
  capital market clearing, or governance choice is investigated; the
  Lean proves the goods-price leg is definitional (see NEGATIVE).
- Ontology version: None exists. No registry entry or version
  identifier covers the Stage 1803 types (`DatedPrimitives`,
  `DatedState`), the Stage 1804 bridge coordinates, or the Stage 1807
  restated target. Descriptively this is the "1803 constructive /
  1804 canonical-bridge / 1807 restated-target" vintage, coexisting
  with the legacy canonical ontology it is bridged to. Assigning it a
  version number now would fabricate registry state that Workstream 1
  has not built (template defect D1).
- Context: None specified. No jurisdiction, institution, calendar
  period or population. Time is an abstract date index `t : ℕ`;
  holders `I`, goods `G` and sectors `J` are arbitrary finite types
  (holders and goods nonempty). The only concrete context is the
  witness (below). Any institutional reading - ESC issuance,
  contestability floor - is vocabulary carried by the imported
  definitions, not a modelled institution with rules, authority or
  enforcement.
- Definitions: Load-bearing definitions, classified per §12's four
  types (the specification nowhere defines the four types, so these
  classifications are judgement calls - defect D6):
  - `path` (this module): iterate Stage 1803 `successor` from an
    initial state. Stipulative/operational: a recursion, no economic
    content beyond `successor`.
  - `DatedState (K, Kc, x)` (1803): productive capital, compute
    capital, ownership shares as real coordinates. Stipulative
    representation; per ROIE §4, `x` is a representation with no
    material entity, observation, recognition rule or rights bundle
    behind it.
  - `DatedPrimitives` (1803): patience `beta`, endowments, linear
    technologies `techA`/`techAc`, depreciation, mixing `lam`,
    retained share, `floorRule`, shocks, entry costs, sector
    technology/capacities, `alpha`, investment split. Stipulative
    parameter bundle; several fields are rules (`lam` mixing),
    several are supplied magnitudes, and `floorRule` is declared here
    and (as Stage 1812 proves for its own `Policy.floorRule`) not
    read by the successor - an inert-field risk carried silently at
    this stage.
  - `output` (1803): `shock t * (techA * K + techAc * Kc)` - linear,
    labour absent. Stipulative production ontology.
  - `wage`, `profit`, `retained`, `dividend`, `income` (1803):
    fixed-share splits of output (`alpha` to profit, `1 - alpha`
    spread over a headcount `labour = card I`), not marginal
    products or market outcomes. Stipulative/constitutive of the
    model's income concept; calling the headcount share a "wage" is
    a naming decision, not a derived labour-market result.
  - `saveRate = beta / (1 + beta)`, `savingAmount`, `consumption`
    (1803): operational form of the derived log-regime optimum
    (optimality proved upstream, Stage 1786/1803 household leg).
    The one definition in the chain with a behavioural derivation
    behind it - conditional on log utility and the two-period
    structure.
  - `claimPrice = aggregateSaving / investment` (1803): stipulative
    accounting ratio. "Price" here means the ratio that clears
    issuance value against aggregate saving by construction.
  - `successor` (1803): depreciated capitals plus investment split;
    shares via `postIssuanceShares` mixing legacy base, own saving
    (weight `lam`) and an equal per-holder share of aggregate saving
    (weight `1 - lam`). Constitutive rule of the ownership ontology:
    this formula *is* what ownership transition means here.
  - `RestatedStrongTarget` (1807): conjunction of budget, goods
    accounting, claim clearing, sector sum, esc stock-flow, successor
    claim accounting and household log optimum. Constitutive target
    predicate, deliberately excluding legacy `s_eq` and the esc
    book-stock identification.
  - Bridge coordinates `bridgeState`, `canonPar` (1804) and the three
    obstruction conditions `SEqCondition`, `ContestCondition` /
    `ActiveCapacityCondition`, `EscLegacyCondition`,
    `EntryCoverCondition` (1804/1805/1807): translation objects
    between the 1803 ontology and the canonical ontology.
  - `earnedFloor` (1805): bound entering the successor-share cap
    `x_i ≤ 1 - earnedFloor`; contestability expressed as a scalar
    floor on the complement share.
- Validity domain: Per headline leg, because the headline is a
  ten-part conjunction and a single validity line would collapse
  exactly what ROIE forbids collapsing:
  - Restated Strong target, successor simplex, earned-floor bound,
    claim-price uniqueness and `claimPrice < 1`: epistemic-formal
    validity established (proved from the definitions under the
    stated hypotheses); institutional validity only in the thin sense
    "consistent with the model's own constitutive rules". Material
    validity: not established - no entity, observation or measurement
    stands behind `K`, `Kc`, `x`. Normative validity: not addressed;
    the mixing rule, equal-split component and floor are premises,
    and proving their consequences does not legitimate them.
  - The three iff obstruction legs (date equilibrium iff `s_eq` +
    contestability + active capacity; esc book stock iff esc legacy
    timing; sector slackness iff entry cover): epistemic-formal
    validity established as exact characterisations of when the
    canonical representation agrees with the constructive one. They
    establish nothing material or normative, and their right-hand
    sides are precisely the points where institutional validity
    under the canonical rules is *not* derived.
  - `path_simplex` (auxiliary, not in the headline): epistemic-formal,
    conditional on per-date domain hypotheses at every date (see
    Assumptions).
- ROIE layers: Covered: V (economic transformation - production
  accounting, saving, investment, ownership successor) and III only
  as frozen types (the ontology is implicit in the Lean structures,
  unversioned). Touched by vocabulary only: IV (esc book stock,
  contestability floor, ballot identities imported from 1809 - no
  recognition rule, rights bundle or authority is constructed).
  Explicitly not covered: I (no material entities or capacities),
  II (no observation, evidence or measurement), VI (no definition
  authority, contestation or appeal over the categories; the
  contestability floor is a scalar bound, not governance), VII (the
  path iterates a fixed successor rule; categories do not evolve and
  no feedback revises them). Invariants: 1 and 2 (recognition ≠
  material existence/condition) satisfied by absence - there is no
  recognition in the module to collapse - and the stage note says so.
  3 (evidence integrity ≠ truth) by absence: no evidence objects. 4
  (status via explicit recognition rule) not satisfied and not
  applicable by construction: ownership status `x` is a state
  coordinate updated by formula, never derived through a recognition
  rule with inputs, trace or appeal. 5 (translation ≠ meaning
  preservation) satisfied by construction in the iff legs: the
  obstructions are proved, named conditions, not assumed away. 6
  (consistency ≠ adequacy) satisfied by disclosure in the note; the
  module itself contains no adequacy test.
- Assumptions: Supplied, not derived: all of `DatedPrimitives`
  (technologies, patience, mixing, retained share, capacities, entry
  costs, shocks, endowments); the initial state `(K, Kc, x)`; and, in
  the headline, twenty domain hypotheses (positive `K`,
  nonnegative `Kc`, simplex shares, nonnegative patience, nonnegative
  wage, positive claim price, nonzero investment and output,
  nonnegative capacities with positive sum, two nonzero-base
  conditions, nonnegative legacy base and saving amounts,
  `0 ≤ lam < 1`, positive aggregate saving and retained profit, at
  least two holders). In `path_simplex` the per-date domain
  (nonnegative legacy base and saving, positive post-issuance base at
  *every* date along the path) is assumed for all `t`, not derived
  from primitives - so simplex preservation along the path is proved
  exactly where its domain is supplied. Derived: successor state and
  shares, income/saving/consumption amounts, claim price as ratio,
  sector allocations, earned-floor bound. Primitives mostly specify
  rules or magnitudes; none supplies the headline conclusion
  directly, but the per-date domain hypotheses in `path_simplex` come
  close to supplying the conditions under which the conclusion is
  the only thing left to check (nonnegativity plus the imported sum
  identity). The three obstruction conditions are, correctly, not
  assumed: they sit on iff right-hand sides.
- Formal results: Label PARTIAL (module, headline and note agree).
  Proved: `successor_x_nonneg` (successor-share nonnegativity under
  the explicit domain); `path_simplex` (simplex preservation along
  the genuine successor path under per-date domains, composing Stage
  1805 `successor_sum`); `claimPrice_unique_of_clearing` (accounting
  uniqueness of the claim price at nonzero investment);
  `bridge_price_not_formed_NEGATIVE` (bridge goods prices uniform -
  see NEGATIVE); `headline_PARTIAL` (restated target; three iff
  obstruction characterisations; successor simplex; earned-floor cap
  and positivity; claim-price uniqueness; `claimPrice < 1`, in the
  positive regime under the twenty hypotheses);
  `headline_witness`; `obstructions_NEGATIVE`. Open / not claimed:
  goods-price formation, labour and capital clearing, Euler payoff
  pricing, derived uniform issuance intensity, governance choice,
  general Strong existence, derivation of the per-date path domain,
  any residual-count upgrade. Compile/evidence status is inherited
  from the branch record (gate CI 140 green); this pilot did not
  recompile, by design, to avoid touching the repo.
- Witness: `witnessPar1810` / `witnessState1810`: two holders with
  patience `1/2` and `1/4`, shares `3/4` and `1/4`, two sectors with
  capacities `1` and `2`, `K = Kc = 1`, zero endowments and entry
  costs, `lam = 1/2`, retained share `1/3`, `alpha = 3/4`. Exact
  values: output `3`, aggregate saving `13/20`, claim price `13/28`.
  Heterogeneity requirement met (two holders differing in patience
  and shares; two sectors differing in capacity); interior values
  (shares strictly between 0 and 1, claim price strictly between 0
  and 1). Honest qualification: `headline_witness` *applies*
  `headline_PARTIAL` internally and discharges every hypothesis by
  computation, but its stated conclusion extracts only a subset of
  the headline (restated target, successor simplex, three exact
  values) - the iff obstruction legs and earned-floor bound are
  proved at the witness inside the proof term but are not part of
  the witness theorem's statement, so a reader of the statement
  alone cannot see them witnessed (defect D4). There is no witness
  for `path_simplex` over all dates; the path result is witnessed
  only at date 0→1 implicitly through the headline successor legs.
- NEGATIVE: Three results are bundled as `obstructions_NEGATIVE`,
  and they are three different kinds of negative, which the template
  field does not distinguish (defect D5):
  (a) Entry-cover failure: at the Stage 1805 witness, sector 1 gets
  positive allocation while inactive and uncovered - imported
  `entry_capacity_NEGATIVE`. This is a same-model-family negative but
  at a *different witness* (1805's, not 1810's) and it negates a
  slackness property, not the headline with one hypothesis dropped.
  (b) Legacy `s_eq` failure at the Stage 1807 restated witness -
  imported `legacy_not_restated`. Again a different (single-sector)
  witness, showing the restated target does not imply the legacy
  condition.
  (c) `bridge_price_not_formed_NEGATIVE`: bridge goods prices are
  equal for every pair of goods, all primitives, all states, by
  `rfl` - uniform by definition. This is a definitional
  non-formation result, the strongest and most honest of the three:
  it proves a claimed phenomenon (relative price formation) is
  absent by construction.
  What is missing against the template's letter: no negative that
  drops one named headline hypothesis at the 1810 witness and shows
  a headline leg failing (e.g. `lam = 1` killing the earned floor,
  or nonpositive aggregate saving breaking `claimPrice < 1`). The
  iff legs partially substitute: they prove the canonical
  conclusions fail exactly when the obstructions fail. But that is
  characterisation, not the template's dropped-hypothesis test.
- Composition: Genuine composition in proof, named: Stage 1804
  `canonical_bridge_PARTIAL` (the three iff legs), Stage 1805
  `successor_sum`, `successor_share_le_earnedFloor`,
  `entry_capacity_NEGATIVE`, Stage 1807 `restated_target_PARTIAL`
  and `legacy_not_restated`, Stage 1803 `claimPrice_clearing` and
  `claimPrice_eq`. Imported but not used in any proof in this
  module: `FirmContestability1808` and `EulerGovernanceTVC1809` are
  imported (1809 ballot identities are mentioned in the header) yet
  no 1808/1809 theorem is applied in the 1810 proofs - the import
  overstates the composition, and an import-graph audit would count
  dependence that the proof terms do not have. No juxtaposition:
  everything proved here lives in the 1803 types or in bridge
  coordinates with proved iff relations to them.
- Representational limitations: Labour is a headcount, not hours,
  effort, skill or capability; the "wage" is a fixed output share
  per head, so no labour supply, unemployment, or wage formation can
  be represented. Production is linear in the two capitals with no
  diminishing returns, no intermediates, no depreciation heterogeneity
  beyond two scalars, and output is a single good (bridge goods prices
  uniform by definition, so relative scarcity is unrepresentable).
  Ownership is a scalar share with no rights bundle: no control,
  voting, liability, transfer restriction or claim seniority is
  distinguished - who bears this exclusion is anyone whose real
  ownership position differs in rights while matching in share.
  Holders differ only in patience, endowment and share; no liquidity
  constraints, no risk, no beliefs. Sectors are capacity weights for
  allocating `K`, not firms: no entry decision, cost structure or
  competition is modelled (entry cover is an obstruction condition,
  not behaviour). The per-date path domain is assumed, so the model
  cannot represent paths that leave the positive regime. Governance
  and contestability appear as a scalar floor bound, not as actors,
  rules or appeals. Material condition of the underlying capital -
  whether `K` is productive, maintained, or even exists - is outside
  the representation entirely.
- Translation: Source: Stage 1803 constructive ontology. Target:
  canonical bridge ontology (Stage 1804 `bridgeState`/`canonPar`),
  with the Stage 1807 restated target as an intermediate predicate.
  Neither side has a version identifier (D1). Preserved, with proof:
  restated-target legs, successor simplex and claim accounting in
  1803 coordinates. Partial/lossy, with exact obstructions proved:
  canonical date equilibrium (preserved iff legacy `s_eq`,
  contestability and active capacity), esc book-stock identification
  (iff esc legacy timing), sector slackness (iff entry cover).
  Dropped/invented: bridge goods prices are invented as a uniform
  coordinate with no relative-price content (proved, NEGATIVE (c));
  distributional detail beyond shares and saving amounts has no
  canonical counterpart named here. Theorem-preservation dispositions
  (§11): the restated legs are preserved under the restatement by
  construction and proof; legacy date equilibrium is *false* at the
  restated witness (counterexample exhibited, `legacy_not_restated`);
  general preservation of canonical theorems under the 1803 ontology
  is open and, where the obstructions fail, provably impossible
  without added hypotheses - the iff legs name those hypotheses
  exactly. This stage is the template working as intended: loss is
  characterised, not smoothed.
- Revision procedure: None exists in the model (no category authority,
  no affected-party appeal - there are no parties, only indices) and
  none is recorded for the module as research artefact beyond the
  programme's standing rules (honest labels, four tests, publish
  gates) and Shehzad's merge/publish decision, which is still
  pending for 1785–1812. Who may challenge the definitions of
  ownership share, claim price or contestability floor, in what form,
  with what evidence: unspecified. The field conflates in-model
  governance (Layer VI) with research governance of the module;
  neither is fillable from the stage itself (defect D3).
- Empirical requirements: No empirical claim is made, so there is no
  prediction to falsify; the identities (simplex, clearing ratio,
  accounting) are true by construction in any data that uses these
  definitions, and false in none. What could be tested is
  representational adequacy, which the stage does not attempt:
  whether observed ownership transitions in an ESC-like institution
  follow the mixing rule (legacy base, own saving, equal split)
  better than simpler competitors (pure pro-rata to saving; pure
  equal split; no-transition), whether a scalar earned floor tracks
  any measurable contestability, and whether claim prices in a real
  issuance system equal the saving/investment ratio or deviate
  systematically (deviation would falsify the accounting-ratio
  representation, not the theorem). Falsifier for the representation:
  a documented issuance where successor shares violate the mixing
  formula while the institution claims to implement it. Simpler
  competitor: static shares. None of this evidence exists; empirical
  work is stopped programme-wide, so the requirement is recorded,
  not scheduled. The template's "falsifier / simpler competitor"
  framing fits behavioural claims and fits accounting identities
  only after this reinterpretation (defect D7).
- Changed statements: No prior semantic specification exists for this
  module, so there is no old/new pair at spec level. Within the
  programme, the load-bearing restatement this stage inherits is
  Stage 1807's: legacy Strong target (with `s_eq` and esc book-stock
  identification as requirements) replaced by the restated target
  (those legs demoted to iff obstructions) - label unchanged PARTIAL,
  and the change is disclosed in the module header and note. The
  ROIE boundary/loss section was added to the stage note in the
  1810–1812 repair round without changing any Lean statement; label
  unchanged. No statement in this module was restated during the
  pilot.

---

## Stage 1811 - `ProductionSavingDecision1811`

### Semantic specification

- Phenomenon: Two decisions and their interface. First, whether the
  production side of the restated economy should be represented by
  the existing Stage 1167 Cobb–Douglas technology (labour, productive
  capital and compute capital inside production, factor prices as
  marginal products, payments exhausting output) rather than the
  Stage 1803 linear technology (labour absent, wage a fixed output
  share, interior hours not a firm optimum at positive wage).
  Second, whether saving remains the derived log-regime optimum
  inside the restated Strong target, with the Euler candidate
  recognised as exactly an income-growth condition rather than a
  consequence of the saving rule. The phenomenon is a modelling
  decision between two production ontologies; the module proves
  properties of each and, honestly, does not integrate them.
- Ontology version: None exists, and here the singular field fails
  structurally: the module contains *two* unversioned ontologies side
  by side - Stage 1167 Cobb–Douglas (`ComputeAugmentedProduction`)
  and Stage 1803 linear dated economy with Stage 1807 restated
  target - with no identifier for either and no translation object
  between them. Descriptively: "1167 Cobb–Douglas" juxtaposed with
  "1803/1807 restated". The template assumes one ontology version
  per module (defect D2).
- Context: None specified, for either ontology. No jurisdiction,
  institution, period or population. The Cobb–Douglas leg is a
  single aggregate production function in scalars `(A, alpha, gamma,
  K, L, Kc)` - no holders, sectors or dates; the 1803 leg has
  holders and dates but no labour quantity. The two legs do not
  share a context in which their coordinates could be compared,
  which is the juxtaposition problem stated in context terms.
- Definitions: Load-bearing definitions:
  - `productionOutput A alpha gamma K L Kc` (this module): alias for
    Stage 1167 `Y = A * K^alpha * L^(1-alpha-gamma) * Kc^gamma`.
    Stipulative production ontology; the alias is a renaming into
    this module's vocabulary, and under ROIE §7 a renaming toward a
    new economic meaning is a semantic revision - here the meaning
    is unchanged (same function), but the alias invites reading
    Cobb–Douglas output as *the* production output of the restated
    economy, which no theorem establishes.
  - `rentC`, `wageC`, `rC` (1167): marginal products of capital,
    labour and compute. Operational definitions of factor prices
    *given* the Cobb–Douglas form; descriptive of no observed price.
  - Stage 1803 `output`, `wage`, `labour = card I`, `income`,
    `saveRate`, `savingAmount`, `claimPrice`, `successor`: as
    classified in the Stage 1810 spec - stipulative linear
    production, fixed-share wage, derived log-regime saving rate,
    accounting-ratio claim price. Note the name collisions across
    the juxtaposition: `wage` (1803, output share per head) versus
    `wageC` (1167, labour derivative) and `output` (1803, linear)
    versus `productionOutput` (Cobb–Douglas) are different objects
    with near-identical names and no identification theorem - the
    exact semantic-drift hazard ROIE §7 names.
  - `firmProfitAtLabour` (1808): firm profit as a function of labour
    input in the 1803 ontology, used to show interior hours are not
    optimal at positive wage. Operational within 1803.
  - `RestatedStrongTarget`, `SEqCondition` (1807/1804): constitutive
    target predicate and legacy obstruction, as in Stage 1810.
  - `EulerCandidate` / Euler leg (1809): consumption-growth equation
    with return `1 / claimPrice`; the headline proves it is
    equivalent to the same equation in incomes. Constitutive
    candidate condition, not a derived optimality result here.
  - Saving "decision": there is no new saving definition in this
    module. The saving content is inherited - the log optimum inside
    `RestatedStrongTarget` at the fixed 1807 witness, and the Euler
    iff. The module title promises a saving decision; the Lean
    delivers a decision *record* (adopt restated target, adopt
    Cobb–Douglas as production restatement, keep derived saving)
    plus interface theorems. That is honestly labelled in the
    header ("decision and interface layer"), but a spec reader
    should not expect a new saving rule.
- Validity domain: Per headline leg (seven conjuncts, two
  ontologies):
  - Cobb–Douglas factor prices positive, Euler exhaustion of output
    by marginal-product payments, wage as labour derivative:
    epistemic-formal validity established under interiority
    hypotheses (`0 < alpha`, `0 < gamma`, `alpha + gamma < 1`,
    `0 < A, K, L, Kc`). Material validity: not established - no
    production process is observed; Cobb–Douglas is a chosen form.
    Institutional/normative: not addressed; marginal-product
    payment is a mathematical property of the form, not a
    legitimacy result about factor shares.
  - Interior hours not a firm optimum in 1803 at positive wage:
    epistemic-formal, and valuable as a NEGATIVE-shaped fact about
    the linear ontology (it cannot represent an interior labour
    choice). No material claim about real firms.
  - Restated target holds and legacy `s_eq` fails at the 1807
    witness: epistemic-formal; establishes the decision is not a
    parameter fit. Institutional validity only relative to the
    model's own rules.
  - Euler candidate iff income growth: epistemic-formal equivalence;
    establishes the Euler leg adds no content beyond income growth
    given the saving rule - a boundary result, not an optimality or
    equilibrium result. Material/normative: open/not addressed.
  - The conjunction itself: no validity domain covers the package as
    one economy, because the legs are not about one economy. This
    is the juxtaposition label doing real work.
- ROIE layers: Covered: V in two incompatible representations
  (production/factor payment in 1167; saving/ownership accounting in
  1803/1807); III as the explicit subject matter - this stage *is* a
  Layer III decision (which production ontology to adopt) recorded
  without Layer VI machinery. Explicitly not covered: I (no material
  production), II (no observation of technology, factor shares or
  saving behaviour), IV (no recognition, rights or institutional
  constitution; factor payment is not an institutional rule here),
  VI (the decision is recorded, but who may contest the production
  ontology, with what evidence and appeal, is unspecified), VII
  (no feedback from production representation to category revision;
  the restatement is a one-off decision, not modelled evolution).
  Invariants: 1–3 by absence (no recognition, no evidence). 4 not
  applicable by construction (no institutional status derived). 5
  (translation ≠ meaning preservation) satisfied by construction and
  disclosure: juxtaposition labelled, non-identification stated in
  header and note, witness values shown to differ (output `2`
  Cobb–Douglas versus `3` linear). 6 by disclosure; no adequacy
  test of either production form.
- Assumptions: Supplied: Cobb–Douglas form and parameters
  `(A, alpha, gamma)` with interiority bounds; factor quantities
  `(K, L, Kc)` as free positive scalars, unrelated to any 1803 state
  (the headline quantifies over an arbitrary 1803 `par, t, z, z'`
  *and* independent Cobb–Douglas scalars - nothing ties `K` to
  `z.K`, `L` to headcount, or `Kc` to `z.Kc`); positive 1803 wage;
  `beta i ≠ -1` for the Euler iff. The restated-target and legacy
  legs are not hypothesised but imported as proved facts at the
  fixed 1807 witness. Derived: factor-price positivity, exhaustion,
  wage-as-derivative (all from 1167), non-optimality of interior
  hours (1808), Euler/income-growth equivalence (1809). Supplied
  versus derived audit: the module derives nothing new
  mathematically - `headline_PARTIAL` is a tuple of five imported
  results plus the two witness facts. That is legitimate composition
  for a decision record, but it means the stage's entire content is
  selection and labelling, and the spec should say so plainly.
  Primitives specify forms and magnitudes; no supplied outcome
  field, but also no derivation connecting the two ontologies -
  the missing migration is the assumption-shaped hole.
- Formal results: Label PARTIAL (module, headline, note agree;
  juxtaposition label added in the repair round). Proved (by
  composition): `headline_PARTIAL` seven-leg package as above;
  `headline_witness`; `restatement_NEGATIVE`. Open / not claimed:
  Cobb–Douglas integration into the 1803 successor, income, saving,
  price and ownership functions (the migration theorem); firm
  quantity and entry optimisation under Cobb–Douglas;
  infinite-horizon household optimisation; general Strong existence;
  any identification of Cobb–Douglas output/wage/payments with 1803
  output/wage/income/successor coordinates. Residual counts
  unchanged; no upgrade.
- Witness: Cobb–Douglas witness `A = 1`, `alpha = 1/2`,
  `gamma = 1/4`, `K = Kc = 1`, `L = 16`: output `2`, factor payments
  `1`, `1/2`, `1/2` (rent, wage bill, compute rent) exhausting
  output. 1803 leg at the 1807 witness (positive wage `3/4`,
  restated target holds, legacy `s_eq` fails); Euler leg at the
  witness successor. Honest qualifications, three: (i) the
  Cobb–Douglas witness is a single aggregate point - no households,
  no sectors, so the template's "at least two heterogeneous
  households/sectors where the claim is about an economy" cannot be
  met for that leg, because the leg's ontology has no households in
  it (defect D4); heterogeneity exists only on the 1803 side of the
  juxtaposition. (ii) `headline_witness` applies `headline_PARTIAL`
  internally but its statement extracts four conjuncts (Cobb–Douglas
  output, exhaustion at the witness, restated target, legacy
  failure); factor-price positivity, wage-as-derivative,
  interior-hours and Euler legs are in the proof term, not the
  statement. (iii) The two witness economies are different economies
  with different outputs (`2` versus `3`) and different labour
  concepts (`L = 16` versus headcount) - the witness therefore
  witnesses the juxtaposition, not a unified economy, and any
  reading of it as one economy's numbers is an error the note
  correctly warns against.
- NEGATIVE: `restatement_NEGATIVE`, two legs, neither of the
  template's dropped-hypothesis form (defect D5): (a) essential
  compute - Cobb–Douglas output at zero compute is `0` while 1803
  linear witness output is `3` (composing 1167
  `no_compute_no_output`). This is a cross-ontology negative: it
  proves the restatement changes the economy, that zero-compute
  states representable in 1803 are annihilating in 1167. It is
  exactly the kind of translation-loss NEGATIVE ROIE §6 requires,
  and the template's same-model framing does not describe it.
  (b) Euler candidate fails at the 1803 witness path (imported 1809
  `euler_NEGATIVE`): the Euler leg is not automatically satisfied
  by the saving rule - a genuine boundary fact, at a fixed witness
  path rather than by dropping a headline hypothesis. Missing
  against the template's letter: a negative dropping one interiority
  hypothesis (e.g. `alpha + gamma = 1` zeroing the labour share, or
  `L = 0`) showing a headline leg failing in the same ontology.
  Those are mathematically easy and their absence is a template-
  compliance gap, not a soundness gap.
- Composition: Composition by import-and-tuple, named: Stage 1167
  `prices_pos`, `euler_augmented`, `hasDerivAt_L`,
  `no_compute_no_output`; Stage 1808 `interior_hours_not_optimum`;
  Stage 1807 `legacy_not_restated`; Stage 1809 `euler_claimPrice_iff`,
  `euler_NEGATIVE`; Stage 1803 `witness_concrete`. Every headline leg
  is an imported theorem applied, none is proved in-module beyond
  assembly. Juxtaposition, labelled as such in header and note: the
  Cobb–Douglas legs and the 1803 legs share no variable, state or
  path; the headline's quantifier structure (arbitrary 1803 state
  *and* independent Cobb–Douglas scalars) makes the non-relation
  visible in the statement itself, which is to the module's credit.
  Import note: `JointMarketOwnershipBalance1810` is imported but no
  1810 theorem is applied in 1811's proofs - the dependence is on
  1803/1807/1808/1809 through 1810's import chain, so the import
  graph again overstates direct composition.
- Representational limitations: Cobb–Douglas leg: constant factor
  shares by construction, unit elasticity of substitution, essential
  inputs (zero compute or zero labour annihilates output - a strong
  representational commitment with real exclusion consequences:
  economies that produce without compute cannot be represented),
  no intermediates, no heterogeneity, no dynamics, factor prices
  defined as derivatives so no market, bargaining or institutional
  wage-setting can appear. 1803 leg: limitations as in Stage 1810
  (headcount labour, fixed-share wage, scalar ownership). Joint
  limitation, the important one: because the ontologies are not
  integrated, the module cannot represent an economy that both
  produces with labour/compute *and* transitions ownership by the
  successor rule; income in one leg is not income in the other, so
  saving, claim price and ownership have no Cobb–Douglas meaning and
  factor payments have no 1803 meaning. Who bears the exclusion:
  any application needing production and ownership in one state -
  which is the programme's eventual target - is exactly what this
  stage cannot yet serve.
- Translation: Source and target: 1803 linear production ontology and
  1167 Cobb–Douglas ontology; direction undecided (the decision
  adopts Cobb–Douglas as the production restatement, but no
  migration is performed). No version identifiers on either side
  (D1/D2). Status: juxtaposition, not translation - no mapping
  object exists. Preserved: nothing is proved preserved; the
  restated-target/saving legs survive only because they remain in
  1803 coordinates untouched. Lost / no counterpart: essential
  compute, labour marginal product and factor exhaustion have no
  1803 counterpart; successor, ownership shares, claim price, sector
  allocation and esc coordinates have no Cobb–Douglas counterpart.
  Changed meaning proved: zero-compute output (`0` versus `3`),
  wage concept (derivative versus output share), labour concept
  (quantity `L` versus headcount). Theorem-preservation
  dispositions (§11): all 1803 theorems remain true about 1803 and
  all 1167 theorems about 1167; preservation under a future
  migration is open across the board, and at least one class is
  provably non-preservable without added hypotheses (positive output
  at zero compute). The theorem that would upgrade juxtaposition to
  translation: a migration defining Cobb–Douglas-based output,
  income, saving, claim price and successor on a shared state, with
  a loss audit and re-proof or NEGATIVE for each restated leg. That
  theorem does not exist and is not claimed.
- Revision procedure: The decision recorded here (adopt restated
  target; adopt Cobb–Douglas production; keep derived saving) is a
  Layer III/VI act performed as research governance: recorded in the
  module header and note, reversible by a later stage, with no
  stated proposal/evaluation/contestation procedure, no affected-
  party representation (there are no parties in either ontology),
  and no criteria stated for what evidence would reverse the
  production decision. In-model appeal: none. As with Stage 1810,
  the field cannot be filled from the stage; unlike 1810, this stage
  *is* a definition-authority act, so the absence is more
  consequential - the template should have forced a decision record
  with reversal criteria (defect D3).
- Empirical requirements: No empirical claim made; both production
  forms are stipulated. Adequacy requirements, recorded not met:
  Cobb–Douglas adequacy would need factor-share stability and
  essentiality tests (does output collapse without compute in the
  target domain? for most real economies, plainly not - which is
  evidence the Cobb–Douglas leg is a modelling device for a
  compute-essential regime, not a general production ontology, and
  the spec should force that scope statement); simpler competitors
  include linear (1803 itself), CES, and Leontief forms, compared on
  share variation. Saving adequacy: log-regime rate
  `beta/(1+beta)` against observed saving responses to income and
  return variation; falsifier: saving rates systematically
  independent of patience proxies or strongly return-sensitive in
  the wrong direction. Euler leg: since it is equivalent to income
  growth given the rule, its empirical content is exactly the
  income-growth prediction, testable as such. No such evidence is
  in hand; empirical work remains stopped.
- Changed statements: The decision itself is the changed statement,
  and it is disclosed: old - legacy Strong target with `s_eq`
  required, linear production as the economy's production concept;
  new - restated target adopted, legacy `s_eq` not parameter-fitted
  (proved to fail at the witness while restated legs hold),
  Cobb–Douglas adopted as production restatement. Label PARTIAL
  before and after; juxtaposition label added to header and note in
  the repair round, which is a label *clarification* (downgrade of
  implied integration), correctly treated as honest progress under
  §11. No Lean statement changed during this pilot; no prior
  semantic spec existed.

---

## Stage 1812 - `GovernmentPolicyConditioned1812`

### Semantic specification

- Phenomenon: How an externally specified government policy (tax
  rate, per-holder transfers, public investment, a declared floor
  rule) conditions household disposable income, consumption and
  saving, and the public budget and public-capital/reserve
  successors, on top of the Stage 1803 economy - Model A only, policy
  as given vector, with no borrowing term in the public budget. Also
  investigated, as boundary phenomena: whether the declared floor
  rule does anything (it does not, proved), and what the Stage 1398
  fiscal bridge loses (the distributional state, proved). Policy
  choice, firm response and policy feedback into production, prices,
  entry or ownership are explicitly not the phenomenon.
- Ontology version: None exists. Descriptively: "1803 dated economy +
  1812 Model A policy layer", bridged to "1398 fiscal system" at
  fixed parameter values. No identifier for the policy ontology, the
  public-state ontology, or the 1398 fiscal ontology; the bridge
  fixes seven-plus 1398 coordinates by hand in the theorem statement,
  which is a translation with no versioned source or target (D1).
- Context: None specified. No jurisdiction, fiscal constitution,
  tax authority, period or population; "government" is a policy
  vector and two state coordinates, not an institution with
  authority, enforcement, compliance behaviour or accountability.
  The interest-free constraint appears as the absence of a borrowing
  term - a modelling decision, not a modelled constitutional rule
  with a recognition/enforcement mechanism. Temporal context: one
  date, one successor step for public coordinates; no policy path.
- Definitions: Load-bearing definitions:
  - `Policy I` (this module): structure with `taxRate`,
    `transfer : I → ℝ`, `publicInvestment`, `floorRule`. Stipulative
    instrument bundle. Three fields are operational (read by
    definitions below); `floorRule` is declared and read by nothing
    - proved inert (`floorRule_inert_NEGATIVE`). Note the name
    collision with Stage 1803 `DatedPrimitives.floorRule` (also set
    to `1/8` at the 1810 witness): two distinct fields, same name,
    same witness value, neither operational in these stages. A
    reader could reasonably believe they are one instrument; the
    Lean says they are two inert declarations. This is a semantic-
    registry debt item in miniature.
  - `PublicState (Kg, Rg)`: public capital and reserves as real
    coordinates. Stipulative representation; no material public
    asset, observation or rights structure behind `Kg`.
  - `disposableIncome i = (1 - taxRate) * income i + transfer i`:
    operational/constitutive definition of post-policy income.
    Note it taxes gross 1803 income (wage share plus dividend plus
    endowment) at a single flat rate with no base definition,
    exemption or compliance margin in this layer.
  - `policySaving = saveRate * disposableIncome`,
    `policyConsumption = disposableIncome - policySaving`:
    operational application of the derived log-regime rate to
    disposable income; optimality composed from Stage 1786
    `log_optimum`.
  - `taxRevenue = taxRate * Σ income`, `publicBalance = taxRevenue
    - Σ transfer - publicInvestment`: stipulative accounting
    definitions; no borrowing, interest, seigniorage or arrears term
    exists to be set to zero - the term is absent, which is stronger
    and less auditable than a parameter fixed at zero.
  - `publicSuccessor deltaG`: `Kg` depreciated plus public
    investment; `Rg` plus public balance. Constitutive successor
    rule for public coordinates; `deltaG` is a free argument, not a
    policy or primitive field.
  - Stage 1398 fiscal system coordinates (imported): tax base, levy
    rate, transfers, infrastructure, upkeep, reserves, exemptions,
    surcharge, compliance, collection cost, shock, base erosion,
    etc. - the richer fiscal ontology this layer bridges to at
    fixed values.
- Validity domain: Per headline leg and per auxiliary theorem,
  because this module's most important results are outside its
  headline (defect D4):
  - Headline legs (household budgets, log optimum on disposable
    income, aggregate disposable identity, public successor
    accounting): epistemic-formal validity established under only
    two hypotheses (`beta i > 0`, disposable income positive for all
    `i`). Institutional validity only relative to the model's own
    accounting rules. Material validity: not established (no
    observed incomes, tax collection, public capital). Normative
    validity: not addressed - tax rate, transfer distribution and
    public investment level are supplied premises; proving the
    budget balances at a supplied policy says nothing about whether
    the policy is legitimate, and the inert floor rule means the
    one nominally normative/contestability instrument has no effect
    to legitimate.
  - `fiscal_balance_bridge`: epistemic-formal equality of balances
    at the fixed 1398 parameter values; explicitly not institutional
    equivalence of fiscal systems.
  - `floorRule_inert_NEGATIVE`, `publicBalance_aggregate_only`,
    `fiscal_aggregate_loss_NEGATIVE`, `unfunded_policy_NEGATIVE`:
    epistemic-formal boundary results; their value is preventing
    material/institutional over-reading of the headline.
- ROIE layers: Covered: V (distribution via tax/transfers, household
  saving on disposable income, public investment accounting) and IV
  by vocabulary only (tax/transfer/floor are named instruments, but
  no recognition rule, obligation, enforcement or authority is
  constructed - a transfer is a real number added to income, not a
  recognised entitlement). III as frozen new types (`Policy`,
  `PublicState`), unversioned. Explicitly not covered: I (no
  material public capital or taxpayer condition), II (no observation
  of income, compliance or collection - the bridge fixes compliance
  at 1 precisely where Layer II would live), VI (no policy choice,
  contestation, appeal against assessment, or definition authority;
  the floor rule that gestures at contestability is inert), VII (no
  feedback from policy outcomes to categories, behaviour or future
  policy). Invariants: 1–2 satisfied by absence plus disclosure
  (recognition of a policy parameter does not establish its effect -
  stated in header and note, and for `floorRule` proved). 3 by
  absence/disclosure: accounting integrity does not establish
  factual adequacy for compliance, collection, etc. - stated. 4 not
  satisfied: entitlement/status is never derived through a
  recognition rule; transfers are supplied per holder. 5 satisfied
  by construction: bridge loss audited in header, note and two
  theorems. 6 by disclosure; no adequacy test.
- Assumptions: Supplied: the entire policy vector (tax rate,
  transfers, public investment, floor rule) as Model A specified
  policy - rules in form, but chosen by nobody in the model;
  public state `(Kg, Rg)`; depreciation `deltaG` as a free argument;
  all Stage 1803 primitives and state underneath. Strikingly absent
  assumptions: the headline imposes no bounds on the policy at all -
  tax rate may exceed 1 or be negative, transfers may be negative
  (a levy by another name), public investment may be negative,
  `deltaG` arbitrary, `Kg`/`Rg` any sign - and every headline leg
  still holds, because they are accounting identities plus the log
  optimum. That is mathematically clean and representationally
  important: the headline cannot distinguish a fiscal system from
  its sign-flipped parody. Derived: disposable incomes, policy
  saving/consumption, tax revenue, balance, successors. Bridge
  assumptions fixed by hand: compliance `1`; collection cost,
  upkeep, exemption, surcharge base/rate, shock, base erosion,
  minimum reserve, spending cap, `income1`, `income2` all `0`;
  reserve target set equal to current reserves; transfer commitment
  set equal to aggregate transfers. Each fixed value is an
  assumption the translation needs, and the loss audit names the
  main ones.
- Formal results: Label PARTIAL (module, headline, note agree).
  Proved: `policy_budget`; `policy_household_optimum` (composing
  Stage 1786 `log_optimum`); `aggregate_disposable`;
  `public_successor_accounting`; `fiscal_balance_bridge` (composing
  Stage 1398 `budget_balance_identity`); `headline_PARTIAL` (five
  legs: budgets, optima, aggregate identity, two successor
  accountings - note the fiscal bridge is *not* a headline leg);
  `headline_witness`; `unfunded_policy_NEGATIVE`;
  `floorRule_inert_NEGATIVE`; `publicBalance_aggregate_only`;
  `fiscal_aggregate_loss_NEGATIVE`. Open / not claimed: endogenous
  policy choice (Model B), firm response to policy, ESC recognition
  dynamics, policy feedback into production/prices/entry/ownership,
  operational floor/contestability control, general equilibrium
  existence under policy, any residual-count upgrade.
- Witness: Stage 1810 heterogeneous witness economy (holders with
  patience `1/2`, `1/4`; shares `3/4`, `1/4`; sectors capacities
  `1`, `2`) with `witnessPolicy`: tax rate `1/5`, transfers `1/10`
  each, public investment `1/4`, floor rule `1/8`; `witnessPublic`:
  `Kg = 2`, `Rg = 1`; `deltaG = 1/2`. Exact values: total income
  `9/4`, tax revenue `9/20`, public balance `0`, public capital
  successor `5/4`, reserves unchanged at `1`. Heterogeneity met on
  the household side; transfers are deliberately equal, which the
  aggregate-loss NEGATIVE then exploits by concentrating them.
  Interior values throughout. Qualifications: (i) `headline_witness`
  applies the headline internally but states only budgets plus exact
  values - the log-optimum and aggregate-identity legs are in the
  proof term, not the statement (D4 again). (ii) The witness balance
  is exactly `0`, a knife-edge chosen for arithmetic clarity; it
  witnesses accounting, not fiscal sustainability, and the
  unfunded NEGATIVE shows the same witness at balance `-9/20` with
  the tax leg removed. (iii) No witness can exhibit the floor rule
  doing anything, because nothing reads it - the witness value
  `1/8` is decoration, now disclosed as such.
- NEGATIVE: Four negatives, four different kinds (D5):
  (a) `unfunded_policy_NEGATIVE`: zero tax with positive transfers
  and public investment gives balance `-9/20`, reserves fall to
  `11/20`; no borrowing term rescues the identity. Closest to the
  template form, but it drops a financing leg that was never a
  headline hypothesis - the headline holds fine at negative
  balance - so it negates an implied sustainability reading, not
  the headline.
  (b) `floorRule_inert_NEGATIVE`: replacing `floorRule` by any value
  changes no disposable income, saving, consumption, revenue,
  balance or successor (all by `rfl`). Parameter-inertness negative,
  exactly as ROIE §7.5 requires; the template's NEGATIVE field
  mentions inert parameters only in a subordinate clause, yet here
  it is arguably the stage's most important result.
  (c) `fiscal_aggregate_loss_NEGATIVE` with
  `publicBalance_aggregate_only`: concentrating both transfers on
  holder 0 leaves balance at `0` while holder 0 disposable income
  rises by `1/10` - aggregate balance does not identify the
  distributional state. Translation-loss negative (§6), general leg
  plus witness instance; again not a dropped-hypothesis negative.
  (d) Implicit: no negative drops a headline hypothesis (`beta > 0`
  or positive disposable income) to show the optimum leg failing -
  e.g. nonpositive disposable income, where the log optimum statement
  cannot even be formed as stated. Template-letter gap, low
  mathematical risk.
- Composition: Genuine composition, named: Stage 1786
  `HouseholdOptimalityDerived.log_optimum` (through the 1803 saving
  rate) for the household optimum; Stage 1398
  `budget_balance_identity` for the fiscal bridge; Stage 1810
  witness definitions (`witnessPar1810`, `witnessState1810`) reused
  as the witness economy - witness reuse, not theorem composition.
  Everything else is proved in-module from the definitions by
  algebra (`simp`/`ring`), appropriately for accounting identities.
  Juxtaposition risk, disclosed: the 1398 bridge is composition at
  fixed parameter values, which the header and note correctly
  re-label as partial lossy translation rather than equivalence -
  the one place where "composition" in the proof-term sense and
  "translation" in the ROIE sense diverge, and the module handles
  it honestly. Import note: `JointMarketOwnershipBalance1810`
  import is used for witness definitions only; no 1810 headline
  theorem is applied, so policy conditioning is not proved to
  preserve any 1810 result (simplex, earned floor, claim price) -
  because policy does not feed into the successor at all.
- Representational limitations: Single flat tax rate on gross
  income: no tax base definition, allowances, progressivity,
  incidence, evasion, compliance, collection cost, or timing - the
  bridge's fixed zeros are the list of what this layer cannot
  represent. Transfers are unconditional real numbers: no
  eligibility, conditionality, recognition, or appeal; who bears
  the exclusion is anyone whose entitlement depends on status the
  model cannot express. Public capital `Kg` produces nothing: it
  depreciates and accumulates investment but enters no production
  function, so public investment has no return, no crowding
  interaction and no welfare consequence in-model. Reserves `Rg`
  have no floor, target or consequence when negative - the unfunded
  path simply continues. No debt instrument exists, so the
  interest-free constraint cannot be violated, priced or compared
  against a borrowing alternative inside the model; it is an
  absence, and absences cannot be stress-tested. No behavioural
  response: labour (headcount), saving rate, entry and production
  are policy-invariant except through disposable income level.
  Distribution is representable in `transfer` but invisible to the
  balance (proved), so any balance-based fiscal rule built on this
  layer inherits that blindness. The floor rule represents
  contestability in name only.
- Translation: Source: 1812 Model A policy layer over 1803. Target:
  Stage 1398 fiscal system. No version identifiers (D1). Preserved,
  with proof: the budget-balance value, at the corresponding fixed
  parameter values (`fiscal_balance_bridge`). Fixed to make it go
  through: compliance `1`; collection cost, upkeep, exemption,
  surcharge, shock, base erosion (and several further coordinates)
  `0`; reserve target identified with current reserves; transfer
  commitment identified with aggregate transfers. Lost: household-
  level transfer distribution (proved, aggregate-only balance),
  all compliance/collection/upkeep/exemption/surcharge/shock/
  erosion variation, any distinction between commitment and
  payment. Invented: nothing on the 1398 side, but the 1812 side's
  absent borrowing term has no 1398 coordinate checked here.
  Theorem-preservation dispositions (§11): balance identity
  preserved at fixed values; distributional conclusions provably
  not preserved (counterexample exhibited); preservation of other
  1398 theorems (reserve-target, cap, erosion dynamics) under 1812
  is open and mostly meaningless until those coordinates exist in
  the policy layer. Upgrade theorem needed: a policy layer carrying
  compliance/collection/distributional state with the bridge proved
  as a projection with named kernel - i.e. the loss audit promoted
  to a factorisation theorem.
- Revision procedure: None in-model: no fiscal authority chooses the
  policy, no taxpayer can contest assessment, no appeal against
  transfer eligibility (there is no eligibility), no procedure
  revises the floor rule - which is doubly absent, since the rule
  has no effect to revise. Research-governance revision: standing
  programme rules plus Shehzad's pending merge decision, as in
  Stages 1810/1811. The disclosure and loss-audit additions in the
  repair round are an example of revision working at research level
  (undisclosed inert field → proved inert and disclosed) without
  any recorded procedure requiring it - good practice, not yet a
  mechanism (D3).
- Empirical requirements: No empirical claim made. Adequacy
  requirements, recorded not met: disposable-income representation
  against observed tax/transfer systems (effective rates versus
  statutory flat rate; compliance and collection margins the bridge
  fixes away - in real systems these are first-order, so the
  bridge's fixed values are the empirical claim most likely to
  fail); saving response to transfers/tax changes at the derived
  log rate versus simpler competitors (fixed saving rate,
  hand-to-mouth consumption of transfers); public-capital
  accumulation with no output return is falsified as representation
  by any measured return to public investment, and should be
  scoped as accounting-only until `Kg` enters production.
  Falsifier for the layer as representation: a policy change whose
  observed disposable-income or saving response has the opposite
  sign to the accounting prediction at unchanged primitives.
  Distributional adequacy cannot be tested through the balance at
  all (proved aggregate-only) - tests must be holder-level.
  Empirical work remains stopped; requirements recorded, not
  scheduled (D7 applies).
- Changed statements: No prior semantic spec; within the programme,
  the repair-round changes are the changed statements and are
  disclosed in header and note: old - `floorRule` presented as a
  policy instrument ("contestability floor rule" in the policy
  vector) with no disclosure that nothing reads it, fiscal bridge
  presented as composition; new - `floorRule_inert_NEGATIVE` proved
  and disclosed as declared-not-operational, bridge re-labelled
  partial lossy translation with `fiscal_aggregate_loss_NEGATIVE`
  and aggregate-loss audit. Labels PARTIAL throughout; the changes
  are downgrades of implied content, honest progress under §11.
  The headline statement itself did not change in the repair round;
  the added theorems sit outside it, which the template does not
  anticipate (D4). No statement changed during this pilot.

---

## Template defects found by the pilot

The plan's done-when condition: three completed specs exist, and any
template field that could not be filled honestly is reported as a
template defect to fix, with the specification revised under its own
rules if needed. The three specs above are complete in the sense that
every §12 field is present and answered from the Lean. The following
fields could not be filled *as the template intends*, even with honest
effort. They are defects in the template (or in its preconditions),
not in these stages alone, and each is stated with the fix the pilot
recommends. No specification text was edited by this pilot; revision
is a separate act under §9/§11, for Shehzad's decision.

- D1. Ontology version presupposes a registry that does not exist.
  All three stages: no version identifier covers their ontologies, so
  the field can only be filled descriptively ("1803/1807 vintage"),
  which is exactly the unversioned coexistence ROIE §5 forbids
  treating as versioning. The template gives no rule for retrospective
  specs of pre-ROIE modules, and inventing tags would fabricate
  registry state. Fix: template should require either a registry
  identifier (Workstream 1 deliverable) or the explicit entry
  `UNVERSIONED - registry debt`, with the debt carried into the
  registry seed list. Until Workstream 1 lands, every spec will fail
  this field in the same way, and the template should say so rather
  than invite plausible-looking version numbers.
- D2. Ontology version is singular; modules can contain two
  ontologies. Stage 1811 juxtaposes Cobb–Douglas and linear
  ontologies with no shared state. The template has no field for a
  second ontology or for the relation type between ontologies inside
  one module (composition / juxtaposition / translation / decision).
  Fix: allow a list of ontology entries, each with its own version
  field, plus a mandatory relation declaration. The juxtaposition
  label currently lives in prose; it should be a structured field
  value, since Workstream 3's ledger needs to enumerate it.
- D3. Revision procedure conflates two governances and fits neither.
  In-model governance (who contests a category, assessment or status
  inside the represented institution) does not exist in any of the
  three stages - there are no parties, only indices - while research
  governance (who may revise the module's definitions, with what
  evidence and reversal criteria) exists only as standing programme
  rules. Stage 1811 shows the cost: it *is* a definition-authority
  act (adopting a production ontology) and the template did not force
  a decision record with reversal criteria. Fix: split the field into
  "Revision procedure (in-model)" and "Revision procedure (research)",
  each allowed the explicit value `none - absence disclosed`, and
  require reversal criteria whenever a module records a decision
  between ontologies.
- D4. The template assumes one headline that contains the results.
  Reality in all three stages: auxiliary theorems outside the
  headline (`path_simplex` in 1810; the fiscal bridge, inertness and
  loss theorems in 1812 - arguably 1812's most important results);
  witness theorems whose statements extract a subset of the headline
  they apply internally (all three stages); a headline that is a
  tuple of imported results (1811). "Formal results", "Witness" and
  "Validity domain: per headline proposition" therefore have no
  well-defined referent without extra structure. Fix: require a
  results inventory (headline legs / auxiliary theorems / boundary
  theorems, each labelled), validity per inventory entry or grouped
  leg, and a witness field that states which inventory entries the
  witness statement actually exhibits versus merely applies in its
  proof term. The heterogeneity requirement also needs an
  aggregate-ontology clause: Stage 1811's Cobb–Douglas leg has no
  households to heterogenise, and the template should require saying
  that rather than silently witnessing heterogeneity on the other
  side of a juxtaposition.
- D5. NEGATIVE field describes one kind of negative; the stages need
  four. Template form: headline fails with one named hypothesis
  dropped, same model (plus a subordinate clause on inert
  parameters). Actual negatives: definitional non-formation (1810
  bridge prices, by `rfl`); obstruction characterisation via iff
  legs (1810); cross-ontology restatement loss (1811 essential
  compute); witness-path failure of a candidate condition (1811
  Euler); unfunded-policy sustainability failure where the headline
  still holds (1812); parameter inertness (1812 `floorRule`);
  translation-loss / aggregate-only identification failure (1812).
  Several are stronger evidence than the template form, and none of
  the three stages contains a literal dropped-hypothesis headline
  negative - partly a stage gap (easy interiority negatives are
  missing in 1811/1812), partly template narrowness. Fix: type the
  NEGATIVE field (dropped-hypothesis / definitional-absence /
  obstruction-iff / inert-parameter / translation-loss /
  cross-ontology), require at least the dropped-hypothesis form or an
  explicit reason it is vacuous, and promote inert-parameter and
  translation-loss negatives to first-class entries, since ROIE §6
  and §7.5 already mandate them.
- D6. Definition-type classification is undefined, and depth is
  unbounded. §12 requires stipulative / descriptive / operational /
  constitutive per load-bearing definition but the specification
  never defines the four types, so classifications above are
  judgement calls another auditor could reasonably reverse. It also
  gives no boundary rule for "load-bearing": Stage 1810 transitively
  imports thousands of definitions; this pilot classified the ones
  the headline's meaning depends on, by judgement. Fix: define the
  four types in §12 (or a referenced section), and bound the field to
  definitions whose change would change a headline leg's meaning,
  with inherited definitions cited to the spec/registry entry that
  classifies them once - otherwise every spec re-litigates the whole
  import cone and classifications will drift between specs.
- D7. Empirical requirements presuppose a behavioural claim.
  Accounting identities (1810 simplex/clearing, 1812 balance) have no
  falsifier and no simpler competitor as theorems; the field only
  becomes fillable after reinterpretation as representational-
  adequacy requirements on the definitions. Fix: split into
  "empirical claim made (or none)" and "adequacy requirements",
  with falsifier/competitor required only where a claim or a
  representation-to-world mapping is asserted, and scope statements
  required where a form is a device for a special regime (1811
  essential compute).
- D8. Context and Changed statements presuppose what pre-ROIE stages
  lack. Context: no jurisdiction/institution/period exists in any of
  the three; the honest fill is a structured absence, which the
  template does not explicitly permit, inviting decorative context
  prose. Changed statements: no prior spec exists for retrospective
  pilots, and the real old/new pairs are at programme level (legacy
  vs restated target; undisclosed vs disclosed inert field), not
  spec level. Fix: explicitly allow `none specified - abstract
  model` for Context (with the consequence stated: no institutional
  validity beyond the model's own rules), and allow Changed
  statements to record programme-level restatements and label
  clarifications, not only spec revisions.
- D9. Composition field does not catch import-without-use. Stages
  1810 and 1811 import modules whose theorems they never apply
  (1808/1809 into 1810; 1810's headline into 1811, which uses only
  its witness definitions). An import-graph audit overstates
  dependence, and the template's "earlier theorems actually used in
  proof, named" catches it only if the spec author checks proof
  terms, as this pilot did by reading. Fix: require the composition
  field to list imported-but-unused modules explicitly, or generate
  the used-theorem list mechanically from proof terms in the audit
  system; do not rely on author memory.
- D10. The plan and the specification disagree on the template.
  Workstream 2's paragraph lists eleven fields; §12 mandates
  sixteen, including Witness, NEGATIVE, Composition, ROIE layers and
  Changed statements. A pilot following the plan alone would have
  omitted exactly the fields where these stages' limitations are
  sharpest. Fix: plan documents should cite §12 rather than
  re-listing fields, so the template has one source of truth.

Fields that worked as intended, for balance: Phenomenon (forced the
title-versus-content check - "JointMarket" with no price formation,
"ProductionSavingDecision" as decision record, "Government" as
policy vector); Validity domain once expanded per leg (the
non-collapse discipline is real and the iff/inert/loss theorems slot
into it naturally); Assumptions with supplied-versus-derived audit
(exposed 1810's per-date domain, 1812's unbounded policy, 1811's
untied scalars); Representational limitations including who bears
the exclusion; Translation with loss audit (1810's iff obstructions
and 1812's aggregate-loss proof are model instances); ROIE layers
with invariants by construction versus by absence (the absence
labelling is doing genuine work in all three).

## Pilot verdict

Done-when assessment against Workstream 2: three completed specs
exist (this document), every §12 field answered from the Lean for
Stages 1810, 1811 and 1812, and every field that could not be filled
honestly is reported above as a template defect (D1–D10) with a
recommended fix. The template is not theatre: it forced findings the
stage notes alone do not state - import-without-use in 1810/1811,
witness statements exhibiting subsets of their headlines in all
three stages, 1812's headline holding for sign-flipped policies, the
`floorRule` name collision between 1803 primitives and 1812 policy,
1811's saving content being entirely inherited, and the absence of
any literal dropped-hypothesis NEGATIVE in the three stages. It is
also not yet a mechanism: without the Workstream 1 registry (D1),
typed NEGATIVE and results-inventory fields (D4/D5), and defined
definition-types (D6), specs will be prose audits whose quality
depends on the auditor, not checkable artefacts.

Stage labels after the pilot: 1810 PARTIAL, 1811 PARTIAL
(juxtaposition), 1812 PARTIAL - unchanged. Residual counts unchanged
0 / 2 / 10. No repository file edited, no CI invalidated, no new
stages, 1813/1814 frozen, no merge or publish. Recommended next
steps, in plan order: Workstream 1 registry seeded with the
unversioned ontologies and the `floorRule` collision named here;
Workstream 3 loss ledger entries for the 1811 juxtaposition and 1812
fiscal bridge using the Translation fields above; specification
revision under its own rules to fix D1–D10 before the template is
imposed on future modules as a gate.
