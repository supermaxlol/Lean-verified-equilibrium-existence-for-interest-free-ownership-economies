# Reflexive Ontology and Institutional Evolution (ROIE)
## Research Specification

> Status sync 2026-12-19: main is at `a707b8a` through Stage 1820
> (main CI run 50444603887 SUCCESS; manifest 1,668 modules / 15,179
> audited declarations / latest_stage 1820; counts 0 closed-conditional /
> 2 NEGATIVE-bounded / 10 PARTIAL; no tag, release or publish). Stages
> 1785-1820 are merged to main; the branch-state and frozen-1813/1814
> statements below are the historical record at preparation time and are
> superseded by this sync. Stages 1821-1880 (Phases B-J, all PARTIAL)
> are merged to main by fast-forward from `closure-phases-b-j`, with
> overlap audits in this directory; no tag, release, publish or Zenodo.

Status: foundational specification, version 1.1, 2026-12-18 (Asia/Dhaka).
Version 1 was adopted earlier the same day; see the v1.1 revision note
immediately below for the old/new statements and the downstream re-audit
this revision does and does not discharge.
This document is a methodological constitution, not a Lean stage and not a
theorem. It governs how every other programme in this research is constructed,
formalised, tested, compared and revised. It is itself revisable: preserving
this thesis as the current foundational position does not freeze the ontology
it describes. Any revision must follow Section 9 (definition authority and
revision) and Section 11 (theorem preservation) applied to this document
itself.

Stage-number expansion is paused until this specification exists and the
existing stack has been checked against it. No new Lean stages are created by
this document. Nothing here merges or publishes anything.

### Revision note - v1.1 (2026-12-18, Asia/Dhaka)

This revision is made under Sections 9.7 and 11 applied to this document
itself: old/new statements are listed, results and labels proved or assigned
under v1 are preserved as v1 results, and no label is upgraded by this edit.
Residual counts are unchanged (0 closed-conditional / 2 NEGATIVE-bounded /
10 PARTIAL); stages 1785-1812 remain on their feature branch, main remains
v2.35 through stage 1784, stages 1813/1814 remain frozen, and nothing is
merged or published by this revision. The six invariants in Section 8 are
unchanged verbatim.

Two changes are made:

1. **Canonical central research question adopted.** The v1 guiding question
   ("How can society organise production and transform its material world
   while ensuring that the authority to define reality, recognise claims and
   determine future possibilities remains contestable, accountable and
   responsive to the reality it represents?") is replaced in Section 1 by
   the canonical question adopted 2026-12-18 02:16 Dhaka, quoted verbatim
   there, together with its governing refinement: institutions do not
   literally define material reality; they define the categories through
   which reality is observed, represented, recognised and governed. The
   change is a sharpening, not a change of thesis: "material conditions"
   replaces "material world", classification and members' future
   possibilities are named explicitly, and "the reality it seeks to
   represent" replaces "the reality it represents" so that representation
   is a claim to be tested (Sections 3, 10), not a success already
   achieved. The question is analysed in Section 1 into four dimensions -
   material transformation, ontological authority, distribution of power,
   institutional accountability - and one central problem: how to
   coordinate, understand and transform the world without the
   representations used to do so becoming unquestionable authority.

2. **Section 12 template defects D1-D10 fixed.** The semantic-specification
   pilot on stages 1810-1812 (`SEMANTIC_SPEC_PILOT_1810_1812.md`, 1,124
   lines) completed three specs against the v1 template and reported ten
   fields that could not be filled as the template intended. Workstream 1
   (`ONTOLOGY_REGISTRY.md`, registry v0.1, 510 lines, seven seed entries)
   and Workstream 3 (`TRANSLATION_LOSS_LEDGER.md`, 659 lines, entries
   T-001 to T-006) have since landed as documents, so the preconditions
   two defects complained about now partly exist. Section 12 is rewritten
   so each defect is addressed in the template's own structure, not merely
   acknowledged: D1 registry identifiers or explicit `UNVERSIONED -
   registry debt`; D2 a list of ontologies with a structured relation
   declaration; D3 revision procedure split into in-model and research
   governance, with a decision record and reversal criteria; D4 a results
   inventory (multiple headline legs, auxiliary and boundary theorems),
   validity per inventory entry, and witness exhibits-versus-applies; D5
   typed NEGATIVEs with inert-parameter and translation-loss as
   first-class kinds; D6 the four definition types defined, with a
   load-bearing boundary rule and inherited-definition citation; D7
   empirical claim separated from representational-adequacy requirements,
   so accounting identities are not assigned fictitious falsifiers; D8
   structured absences permitted for Context and programme-level entries
   permitted for Changed statements; D9 imported-but-unused modules listed
   explicitly, with the checking method stated; D10 one authoritative
   field list (18 fields) in Section 12, which plan documents must cite
   rather than re-list. The mapping table at the end of Section 12 records
   the disposition of each defect.

What this revision does **not** do, stated plainly so the documents are not
overclaimed as mechanisms: the registry's version identifiers are
retrospective and are not tagged in Lean source, so citing one does not
retroactively version a theorem; the loss ledger records six audited cases
and is not a general translation mechanism; no Layer I-III object
separation exists as shared Lean types; material validity for the economic
domain remains unestablished; the Layer II oracle/input-truth gap remains
open; normative validity is established by no programme and meta-governance
(Section 9 applied to our own ontology) remains specified but not
formalised; and the reflexive-benefit claim remains withdrawn. A template
that can now be filled honestly is an audit instrument, not evidence that
the things it audits are adequate.

---

## 1. Canonical thesis

> An economy is a recursively evolving system of production, recognition,
> classification and institutional coordination. Its participants do not
> merely allocate pre-existing economic objects; they continuously produce,
> maintain, contest and revise the categories through which entities,
> resources, ownership, evidence, rights and opportunities become economically
> meaningful. These categories are constrained by material reality while
> shaping the institutions and actions through which that reality is
> transformed. Consequently, power includes the authority to define,
> recognise, classify, verify, contest and revise the categories governing
> economic life.

Canonical central research question (adopted 2026-12-18 02:16 Dhaka,
verbatim; this wording governs wherever the guiding question is quoted):

> How can society organise production and transform its material conditions while ensuring that the authority to define, classify and recognise reality-and to shape the future possibilities of its members-remains contestable, accountable and responsive to the reality it seeks to represent?

Governing refinement, part of the question's meaning and not commentary on
it: institutions do not literally define material reality. They define the
categories through which reality is observed, represented, recognised and
governed. An institution can make cattle legible as collateral; it cannot
make an unhealthy animal healthy by classifying it as healthy (Corollary 3
below, invariants 1-2). "Define, classify and recognise reality" in the
question is therefore always read as authority over representation and
recognition, constrained by a material reality that can contradict the
representation - which is why responsiveness to that reality is a separate
requirement in the question, tested under Section 10, and not guaranteed
by contestability or accountability alone.

The question has four dimensions, and a programme claim must state which
of them it addresses and which it leaves open:

1. **Material transformation** - organising production and changing
   material conditions: entities, capacities, constraints (Layer I, V).
2. **Ontological authority** - who defines, classifies and recognises:
   categories, attributes, evidence standards, semantic boundaries
   (Layers III, VI).
3. **Distribution of power** - how that authority, and the future
   possibilities it shapes for members, is distributed, converted between
   domains, concentrated or dispersed (Layers IV-VI).
4. **Institutional accountability** - whether the authority remains
   contestable, accountable and responsive: proposal, evaluation,
   adoption, contestation, separation of authority, and revision when
   reality contradicts the categories (Sections 9-10).

The central problem the four dimensions compose: how to coordinate,
understand and transform the world without the representations used to do
so becoming unquestionable authority. Every programme in Section 13 is a
partial instrument for this problem; none of them, and no conjunction of
their headlines, is yet an answer to the question as a whole, and none may
be presented as one.

Corollaries that are part of the thesis, not commentary on it:

1. **The economy has a category-producing function.** Before an institution
   can distribute something, it must determine what that thing is: asset or
   not, owned by whom, legitimate or not, eligible or not. Those answers
   determine borrowing, investment, participation and rights. Category
   production is analytically prior to any particular allocation decision,
   but historically categories and distributions develop together.
2. **Recognition and exclusion are productive forces.** Non-recognition can
   restrict financing, causing underinvestment, weak records and infrastructure,
   which institutions then read as evidence the sector is risky, reproducing
   the original classification. Recognition can run the loop in reverse.
   Neither loop is inevitable; both are causal hypotheses requiring empirical
   investigation, never universal laws.
3. **Ontological power is a form of power.** Authority over categories,
   attributes, evidence standards, relationships and revision determines
   institutional legibility: what becomes visible and actionable. It is not
   power over material truth. An institution can make cattle legible as
   collateral; it cannot make an unhealthy animal healthy by classifying it
   as healthy. This boundary prevents both naive realism (categories merely
   mirror the world) and unlimited social constructivism (categories create
   material reality at will).
4. **Definitions are inside the system modelled.** Reality constrains the
   definitions through which it is understood. Those definitions shape the
   institutions and actions through which reality is transformed. The
   transformed reality then changes what can meaningfully be defined.
   Formally, with W = material and institutional world, O = conceptual
   ontology, E = observations and evidence, R = recognition rules,
   A = institutional actions, G = governance of conceptual revision:

   ```
   E_t     = Observe(W_t, O_t)
   A_t     = Act(W_t, O_t, R_t)
   W_{t+1} = Transition(W_t, A_t)
   O_{t+1} = Revise(O_t, E_{t+1}, C_t, G_t)
   ```

   where C_t records contradictions and inadequacies discovered. Definitions
   do not revise themselves when they become inadequate; who can propose,
   accept, contest and bear the consequences of revision is itself part of
   the political economy (Section 9).
5. **Mathematical closure is not conceptual closure.** Behind every theorem
   stand two questions. Mathematical: does the conclusion follow from the
   definitions and assumptions? Ontological: do those definitions and
   assumptions adequately represent the phenomenon? Both are necessary;
   neither substitutes for the other. Lean proves consequences inside a named
   semantic version. It does not prove a final ontology of society.

Definition types must be distinguished wherever a definition does work:

| Type | What it does | Example |
|---|---|---|
| Stipulative | Fixes meaning for one analysis | A period is one year |
| Descriptive | Attempts to represent something that exists | Productive capacity |
| Operational | Specifies measurement or classification | Creditworthiness threshold |
| Constitutive | Establishes institutional status or rights | Legally recognised collateral |

Operational and constitutive definitions participate in creating the
phenomenon they describe. A bank's eligible-collateral definition determines
which assets become financeable, changing investment, demand and market
structure. It still cannot make an unproductive machine physically productive.

The four types are defined, with the test for each and the boundary rule
for "load-bearing", in Section 12.2; the table above is a summary, and
Section 12.2 governs classification in semantic specifications. One
distinction from the ontology registry applies everywhere: most Lean
definitions are stipulative inside the model and would become operational
or constitutive only if an institution adopted them. That adoption has not
happened for any current programme, so a definition's type inside the model
and its type under a hypothetical adopting institution are recorded
separately, and no entry may be read as if adoption had occurred.

---

## 2. The seven layers

ROIE is organised in seven layers. Every programme, module and claim must be
locatable in this structure, and must state which layers it does not cover.

### I. Material reality
Entities, states, relationships, productive capacities and physical
constraints. Land, cattle, machines, bodies, energy, labour capability.
Properties here do not depend on institutional recognition, though access
to them and their economic consequences do.

### II. Observation and knowledge
Measurement, evidence, provenance, uncertainty and interpretation. Observers
and instruments are part of this layer; an IoT sensor produces observations
requiring provenance, calibration and validation, not truth by itself.
What can be observed is already shaped by Layer III categories.

### III. Conceptual ontology
Categories, attributes, identities, relationships and semantic boundaries.
What counts as an asset, owner, claim, institution, evidence, productivity,
eligibility, power or viable system. Ontologies are plural, versioned and
translatable (Sections 5-7), never assumed universal or final.

### IV. Institutional constitution
Recognition, rights, obligations, contracts, standards and authority.
Recognition rules convert claims expressed in an ontology into recognised
statuses and rights bundles. ESC Finance lives primarily here: events become
recognised states, rights and obligations.

### V. Economic transformation
Production, ownership, finance, allocation, investment and distribution.
The Lean economics programme lives primarily here, under explicit ontologies
supplied by Layers I-IV.

### VI. Ontological governance
Revision, contestation, competing representations, interoperability and
institutional power over definitions. Who proposes, approves, challenges and
revises categories; separation of authority; appeal; standards-setting.
Power architecture and access-gate programmes live largely here and in
Layer IV.

### VII. Reflexive evolution
How the transformed world produces new evidence, relationships and conceptual
requirements, feeding back into Layers I-VI. Cybernetics, the Full Formula
recursion S_{t+1} = T(S_t, Gamma(S_t)), OWRV viability under changing
conditions, and empirical political economy testing representational adequacy
all operate here. Gamma itself, the decision architecture, is part of the
state that must be reproduced without capture.

Layer relations are recursive, not a pipeline. Layer III shapes what Layer II
can observe; Layer IV decisions transform Layer I; transformed Layer I
exposes Layer III inadequacies; Layer VI decides whether Layer III changes.

---

## 3. Four validities

Every proposition in every programme concerns at most the validity domains it
explicitly claims. The four are non-collapsible; none implies another without
a named bridge argument and its own evidence.

| Validity | Fundamental question | Typical failure |
|---|---|---|
| Material | Does it correspond to reality? | Recognised asset is not productive |
| Epistemic | Is there adequate, reliable evidence? | Healthy cow, insufficient records |
| Institutional | Does it satisfy applicable recognition rules? | Reliable evidence, unrecognised credential |
| Normative | Are the rules and consequences legitimate? | Correctly applied rule unjustifiably excludes |

Non-collapse is formal, not rhetorical:

```
Reality /= Evidence /= Recognition /= Legitimacy
RecognisedAsset(x)  does not imply  Productive(x)
Productive(x)       does not imply  Financeable(x)
```

A model must specify, per entry in its results inventory (Section 12,
field 6: headline legs, auxiliary theorems and boundary theorems, since a
module may have several headlines and load-bearing results outside all of
them), which validity it establishes and which it merely assumes, supplies,
or leaves open. A theorem establishing
institutional validity under a rule says nothing about normative legitimacy
of that rule. A proof of computation establishes neither material truth of
inputs nor epistemic support for output claims. Correct application of a
formal rule is provable in Lean; moral legitimacy of an arbitrarily supplied
rule is not established by proving the associated theorem.

---

## 4. Entity and representation

The entity is separated from every representation of it. This is a mandatory
architectural decision, not a modelling preference.

For any entity, six propositions are distinct and none automatically implies
another:

1. Does it exist? (material existence)
2. What is its actual condition? (material state)
3. Who has relationships with it? (possession, control, benefit, liability)
4. What can be established about it? (evidential status)
5. What does an institution recognise? (institutional recognition)
6. What economic actions become possible? (economic status)

Canonical object separation:

| Object | Function |
|---|---|
| `MaterialEntity` | Underlying independently existing entity; persistent identity |
| `MaterialState` | Its actual condition and properties at a time |
| `Observation` | What a particular observer or instrument measures or records |
| `EvidenceRecord` | Provenance, scope, time, integrity, verifier, rule context of an observation |
| `OntologyVersion` | Conceptual schema representing entities and relationships |
| `InstitutionalClaim` | A claim expressed using that ontology |
| `RecognitionRule` | Rules under which the claim is recognised, with version |
| `RecognizedStatus` | Resulting institutional status |
| `RightsBundle` | Rights and obligations attached to recognition |
| `OntologyRevision` | Proposal or authorised transition to a new schema |

Material identity persists while representation, condition, relationships and
institutional status change. The same animal is simultaneously represented in
a bank ontology (collateral value, enforceability, risk), a veterinary
ontology (health, disease, vaccination, welfare), a farmer ontology (labour,
milk, offspring, feed cost, income) and an insurer ontology (mortality risk,
coverage, exclusions). No representation replaces the entity; the bank's
representation must not become the veterinary one merely because the bank has
more institutional authority, and bank recognition must not determine actual
health.

Consequences for existing code: a state coordinate such as an ownership
share `x` in a dated state `(K, Kc, x)` is a representation with no material
entity, observation, recognition rule or rights bundle behind it unless those
are explicitly constructed. That is acceptable inside a named semantic
version provided the note states it; it is a violation to present the
coordinate as if the layers beneath it had been established. Invariants
satisfied by absence (recognition is absent, not distinguished) must be
labelled as satisfied by absence.


---

## 5. Plural, versioned ontologies

Rule: do not assume one universal ontology is the correct representation of
every economic object.

Multiple ontologies O_1, ..., O_n may represent different institutional
perspectives simultaneously, and successive versions of one ontology may
coexist while results are compared. Examples: ontology V1 recognises cattle
as individually owned livestock; V2 separates identity, health, productive
capacity and ownership rights; V3 supports fractional ownership, cooperative
rights and verified milestone records. The entity need not change identity;
its institutional representation evolves.

Requirements:

1. Every ontology carries an explicit version identifier and context of
   validity (institution, jurisdiction, time period, purpose).
2. A definition must never silently change underneath a theorem. Semantic
   versions are preserved; old results remain results about the old version.
3. Provisional status is recorded: which distinctions are hypotheses, which
   alternatives were considered, what evidence would challenge them.
4. Taxonomies (for example the 16 power domains) are initial analytical maps,
   not claims of mutually exclusive or exhaustive natural kinds. Domains may
   split, merge or be reclassified; that is revision under Section 9, not
   silent editing.
5. Interoperability does not mean forcing everyone into the same categories.
   It means explicit translation with audited loss (Section 6), conflict
   detection, and an account of why a representation excludes an attribute.
6. Versions are registered, not improvised. The ontology registry
   (`ONTOLOGY_REGISTRY.md`, v0.1, 2026-12-18) is the register of record:
   seven seed entries (ownership, asset/collateral, saving, viability,
   contestability, ESC schema, eligibility/appeal) with retrospective
   version identifiers (for example `OWN-1`, `SAV-s`, `CON-1i`), definition
   types, validity established versus supplied/open, dependents, and
   translation status - six entries labelled UNTRANSLATED COEXISTENCE -
   DEBT and saving PARTIALLY TRANSLATED - MIGRATION DEBT. A semantic
   specification cites registry identifiers where they exist and records
   `UNVERSIONED - registry debt` where they do not (Section 12, field 2);
   inventing a plausible-looking version tag is prohibited, because it
   fabricates registry state. The registry is a document and a debt
   register, not yet a mechanism: its identifiers are not tagged in Lean
   source, citing one does not retroactively version a theorem, and its
   dependency lists are representative rather than exhaustive
   reverse-dependency closures. Tagging modules and generating closures
   mechanically remain open work, and until they exist a theorem's ontology
   version is whatever its own definitions say, read in place.

## 6. Translation and information loss

Mappings between ontologies are explicit objects:

```
T_ij : O_i -> O_j
```

A mapping may be partial (some concepts have no equivalent), lossy (some
information disappears), many-to-many, context-dependent (valid for one
purpose, not another), or disputed. Every translation used in a proof,
bridge or composition requires an information-loss audit recording:

- source and target ontology versions;
- which concepts, attributes and relationships are preserved, merged, split,
  dropped or invented;
- assumptions fixed to make the translation go through (for example a fiscal
  bridge fixing compliance at 1 and collection cost, upkeep, exemption,
  surcharge, shock and erosion at 0 is a lossy translation, and must be
  presented as one, not as composition);
- whether distributional, temporal or relational state is lost (a public
  balance depending on transfers only through their aggregate loses who
  received what; that loss must be named and, where possible, exhibited by a
  NEGATIVE: concentrating transfers leaves the balance unchanged while
  changing individual disposable income);
- which theorems are claimed to survive the translation, with proof or with
  an explicit OPEN label (Section 11).

Juxtaposition is not translation. Placing Cobb-Douglas factor-price legs
beside a linear-technology successor economy, with no identification theorem
and no shared entity or path, is an interface juxtaposition and must be
labelled as such. A restatement that changes meaning (zero compute giving
zero Cobb-Douglas output where the linear technology gives positive output)
is evidence about the translation, and such NEGATIVEs are required, not
optional.

Loss audits are recorded in the translation/loss ledger
(`TRANSLATION_LOSS_LEDGER.md`, 2026-12-18), whose entry format - source and
target versions, preserved, lost (including distributional, temporal and
relational state), invented, theorem needed to upgrade, label and
Section 11 disposition per affected theorem - is the required format for
every audit under this section. Its six entries are the worked instances:
T-001 (stage 1811 Cobb-Douglas beside the linear successor economy:
juxtaposition, universal identification false), T-002 (stage 1812 fiscal
bridge from stage 1398: partial lossy translation, distributional
identification false), T-003 (stage 1812 `Policy.floorRule`: declared but
not operational, the inert-parameter template), T-004 (kappa semantic
split), T-005 (legacy `s_eq` to restated target), T-006 (ESC book stock
versus successor base). A semantic specification cites the ledger entry
where one exists (Section 12, field 13) rather than restating it. The
ledger is six audited cases in a required format, not a general
translation mechanism: most coexisting versions in the registry still have
no translation object and no ledger entry, and that absence is debt, not
interoperability.

## 7. Semantic versions in Lean

Lean gives local precision inside a specified semantic framework. The
following rules make that precision honest:

1. Definitions are exact within a named version and context; the version -
   or, for a module containing several ontologies, each ontology's version
   and the relation between them - is recorded in the module's semantic
   specification (Section 12, field 2), citing the ontology registry where
   an entry exists and `UNVERSIONED - registry debt` where none does.
2. Renaming a concept to a new economic meaning is a semantic revision.
   Old name, new meaning, downstream re-audit: all three are listed. A
   compatibility alias is temporary and labelled; it must not silently carry
   the old meaning into new theorems. (Precedent: beta patience, saveRate,
   saved amount and omega allocation weight are four objects; conflating
   them produced a proved impossibility, not a bridgeable gap.)
3. Redefining a widely used operation is a programme-level migration, not a
   local edit: downstream cone size, falsified NEGATIVEs and changed
   statements are audited before, not after.
4. Mutual dependence between concepts is represented through time-indexed
   transitions or explicit fixed-point equations. Fixed points need not
   exist, be unique or be stable; existence, uniqueness and stability are
   theorems to prove or NEGATIVEs to exhibit, never assumptions hidden in a
   definition.
5. A declared field with no operative consequence is an inert parameter.
   It must either be proved inert by an explicit NEGATIVE (changing it
   changes no income, saving, balance or successor), be removed or renamed,
   or be connected through an explicit rule. Undisclosed inert instruments
   (a contestability floor field used in no definition) violate this
   specification. A governance rule that alters no feasible action or
   outcome is not yet an operational governance mechanism.
6. Supplied outcomes remain PARTIAL. A primitive may specify a rule; it may
   not supply the outcome the rule should produce. Kill criterion: if a
   construction needs a new supplied outcome field, label PARTIAL, stop that
   leg, and name the missing derivation. Do not conjoin separate legs or
   separate tuples and present the conjunction as one equilibrium, one gate
   system or one economy.
7. Labels are taken from the Lean itself: PROVED, PARTIAL, OPEN, NEGATIVE,
   and for cryptographic work PROVED-CONDITIONAL, IMPLEMENTED-TESTED,
   FORMALLY-LINKED kept distinct. Compile-clean is not closure. Green CI
   certifies the statements as stated, including their PARTIAL scope.

## 8. The six invariants

These govern all programmes and all future modules. A module that cannot
state how it respects each invariant, or that it satisfies one only by
absence, is not ready to integrate.

1. **Recognition does not establish material existence.**
   A recognised claim, credential or status does not prove the underlying
   entity or event exists. Existence requires its own material and epistemic
   argument.
2. **Recognition does not establish material condition.**
   Recognised collateral need not be productive; a recognised qualification
   need not indicate current capability; classification as healthy does not
   make an animal healthy.
3. **Evidence integrity does not automatically establish factual truth.**
   Provenance, signatures, commitments and proof soundness establish that
   records are authentic and unaltered and that a computation followed a
   specified relation. They do not establish that source data were true,
   that a citation supports a claim, or that an AI output is factually
   correct. Computation proof is not data truth.
4. **Institutional status must be derived through an explicit recognition
   rule.** Status, eligibility, rights and obligations follow from a named,
   versioned rule applied to named inputs, with decision trace: outcome,
   reasons, evidence used, rule version, procedural requirements, appeal
   route. Status assumed as a structure field or hypothesis package is
   supplied, and labelled PARTIAL.
5. **Translation between ontologies does not automatically preserve
   meaning.** Every bridge carries the Section 6 loss audit. Numerical
   coincidence between witnesses of two models is not identification of the
   models; coincident values would not identify the economies either.
6. **Internal consistency does not establish representational adequacy.**
   A proved theorem inside a model, a green build, and a consistent ontology
   are separate achievements from the model adequately representing reality.
   Adequacy is tested under Section 10.

## 9. Definition authority and revision

Ontological power is a formal research object: authority to create
categories, select relevant attributes, set evidential requirements, define
relationships, approve translations, accept or reject revisions, and
determine who can challenge those decisions.

The model of revision must specify:

1. **Proposal:** who may propose a new or revised category, in what form,
   with what evidence and affected-party representation.
2. **Evaluation:** which validity domains are assessed (material fit,
   epistemic support, institutional compatibility, normative legitimacy),
   by whom, with what independence from beneficiaries of the current
   definition.
3. **Adoption:** the authorised decision procedure, rule version created,
   transition period, and treatment of claims recognised under the old
   version.
4. **Contestation:** appeal routes for affected parties, correction of
   records, independent review, alternative pathways, and remedies that can
   actually reverse or remand a decision. An appeal that cannot change
   anything is not meaningful contestability.
5. **Separation of authority:** observation, recording, verification,
   recognition, authorisation, enforcement, audit, appeal and amendment are
   distinct capabilities. Nominal separation is not effective independence:
   shared funders, appointing authorities or information providers must be
   modelled. Concentration is measured per domain and across domains;
   network centrality alone does not prove control.
6. **Lock-in and capture:** beneficiaries of existing definitions may gain
   resources and influence to preserve them. Revision governance must model
   this feedback, including capture migrating to standards, credential
   issuers, verification infrastructure and proof-system governance.
7. **Revision of this specification:** ROIE itself is versioned. Changes to
   the thesis, layers, validities or invariants require a listed old/new
   statement, downstream re-audit of programmes governed by it, and
   preservation of results proved under the prior version as results about
   that version.

Institutional viability under ROIE is therefore multi-dimensional:

```
K_institutional = K_operational ∩ K_contestable ∩ K_private ∩ K_verifiable
```

Operational: legitimate functions continue. Contestable: records and
decisions can be challenged and corrected. Private: unnecessary disclosure
and aggregation are constrained; institutions verify the minimum condition
necessary for a decision while individuals retain maximum legitimate control
over private information. Verifiable: claims and computations can be
independently checked. None substitutes for another: a private but unjust
rule remains unjust; a verifiable computation over false data remains false;
a contestable system demanding total disclosure still creates informational
domination; a privacy-preserving credential from a monopoly issuer still
concentrates authority. Accountability also consumes resources: verification,
audit, appeal and maintenance capacity belong in the viability constraint,
connected to the public budget, not assumed free.


---

## 10. Representational adequacy testing

Adequacy is the empirical and conceptual confrontation of a semantic version
with the phenomenon it claims to represent. It is not discharged by proof,
simulation or internal consistency.

### 10.1 What must be specified before testing
- The phenomenon and the population, institution and time context.
- The ontology version and the distinctions it asserts matter.
- Predictions or implications that could fail, stated before looking at
  outcomes where the design allows, with simpler competitor models.
- Which validity domain each test addresses. A test of institutional
  validity (rules applied as written) is not a test of material validity
  (claims correspond to reality) or normative legitimacy.

### 10.2 Evidence standards
- Preregistration or an equivalent dated record for confirmatory claims;
  multiplicity control; holdouts not tuned on; negative and shuffled
  controls; results reported either way.
- Withdrawn or falsified claims stay withdrawn. A failed registered
  prediction is not rescued by retuning the same holdout. (Standing
  precedent: memory-benefit and reflexive-positive-feedback-benefit claims
  are withdrawn; the real-data dwell-by-memory prediction was falsified as
  registered; later studies do not rescue them.)
- Simulation numbers are never proved facts about the world. Lean proves
  conditional structure; simulation explores; data decide adequacy.
- Causal discipline: distinguish causal influence from association,
  selection and network position. Recognition/exclusion loops, wealth-to-
  power conversion and classification feedback are mechanisms to identify
  with explicit designs, not correlations to narrate.
- Measurement ontology: indicators bind to sources, units, dates, provenance
  and limitations. A measure that becomes a target can cease to measure the
  phenomenon (Goodhart); evaluation definitions change the behaviour of the
  system measured, which is itself a Layer VII effect to model.
- Population pathways are specified mechanism by mechanism (economic
  arrangements to material exposures to health and capability to future
  opportunities). No direct theorem from inequality to biology; each link is
  separately evidenced.

### 10.3 Failure handling
When adequacy fails, classify the failure before repairing:
wrong statement (restate with listed old/new), missing derivation (derive or
label OPEN), impossible unconditional claim (prove the NEGATIVE boundary),
scope exclusion (state the excluded domain), or ontology inadequacy (revise
under Section 9 with translation audit). Parameter fitting to force an
identity (for example forcing a saving-compatibility equation by choosing
parameters) is prohibited: investigate why each side takes its value and
whether the condition has the correct economic interpretation.

### 10.4 Adequacy of definitions themselves
For each load-bearing definition, record: cases it classifies wrongly or
cannot represent; attributes it excludes and who bears that exclusion;
alternative definitions considered; contexts where a different ontology is
required; and the revision trigger (what observation would force D_{t+1}).

## 11. Theorem preservation across semantic revision

When ontology or definitions change from version 1 to version 2:

1. Both versions are retained. Version 1 theorems remain true statements
   about version 1; they are never silently re-read as version 2 results.
2. A translation `Translate_{1->2} : Model_1 -> Model_2` is defined where
   possible, with its Section 6 loss audit. Where no translation exists,
   that non-existence or partiality is stated, not papered over.
3. For each affected theorem, one of four dispositions is recorded:
   preserved (proved under version 2, possibly via translation), preserved
   under added hypotheses (hypotheses named), false under version 2
   (counterexample exhibited), or open under version 2.
4. Information lost under the old definition is identified: states or
   distinctions version 1 could not represent do not acquire retroactive
   version 1 theorems.
5. Whether version 2 is a refinement of version 1 or a different
   interpretation is stated with evidence. Refinement claims require the
   embedding or projection and its properties; otherwise the versions are
   plural ontologies under Section 5.
6. Changed statements are listed old/new in release notes, with label
   changes. Downgrading a label on revision is honest progress; upgrading
   requires the new proof, witness and NEGATIVE under the new version.
7. Evidence follows the version: manifest, source hashes, axiom audit and
   declaration inventory are regenerated from the actual integrated build
   after any source or root change. A stale-manifest retained-evidence
   failure is an evidence gap, not a mathematical error, and is closed by
   regeneration and rerun of both CI jobs, never by patching one hash.

## 12. Mandatory semantic specification template

Every future module, stage note and programme document carries this
specification. A module without it is a draft, whatever its compile status.
Retrospective specifications of pre-ROIE modules follow the same template;
where a field's honest content is an absence (no registry entry, no
context, no in-model governance, no prior specification), the field
records the structured absence values defined below rather than decorative
prose. An absence honestly recorded is a completed field; an absence
dressed up as content is a defect in the specification.

### 12.1 One authoritative field list

The template has **18 fields**, listed in Section 12.3. That list is the
single source of truth. It supersedes both the 16-field list in v1 of this
specification and the 11-field list in the Workstream 2 plan paragraph,
which omitted Witness, NEGATIVE, Composition, ROIE layers and Changed
statements - exactly the fields where the pilot stages' limitations were
sharpest. Plan documents, checklists and summaries must cite this section
("semantic specification per ROIE Section 12") rather than re-listing the
fields. If a document re-lists fields for convenience and the lists
disagree, this section governs and the disagreement is a defect in that
document, to be corrected by replacing the list with a citation. Adding,
removing or renaming a field is a revision of this specification under
Sections 9.7 and 11, with old/new field lists recorded; it is never done by
editing a plan.

### 12.2 Definition types and the load-bearing boundary

Field 4 classifies definitions using these four types. The test for each
type is part of the definition; a classification that cannot state which
test it passes is a judgement call another auditor may reverse, and must be
flagged as such.

- **Stipulative.** The author fixes the meaning for this analysis. Test:
  the definition makes no claim about anything outside the model, so it
  cannot be *wrong* about the world; it can only be inconsistent,
  ill-chosen, or changed. Changing it is a semantic revision (Section 7.2),
  not a correction of fact. Example: a period is one year; an ownership
  share coordinate `x` on the simplex.
- **Descriptive.** The definition attempts to represent something that
  exists independently of the definition. Test: there is a fact of the
  matter the definition can misrepresent, so representational-adequacy
  testing (Section 10) applies to it. Example: productive capacity of a
  machine; patience as a property of a household.
- **Operational.** The definition specifies a measurement or classification
  procedure: what is observed, by whom or what instrument, against what
  threshold, with what error and provenance. Test: two competent appliers
  with the same inputs reach the same classification, and the procedure's
  failure modes (measurement error, gaming, Goodhart effects) are
  statable. Example: a creditworthiness threshold; a saveRate derived by a
  stated rule from stated inputs.
- **Constitutive.** The definition establishes institutional status or
  rights: under a named institution's rules, satisfying it *makes*
  something recognised collateral, an eligible claimant, a legal owner.
  Test: the status exists because the rule says so, and would not exist
  without an adopting institution to enforce it. Example: legally
  recognised collateral; ESC recognition creating a duty/right pair inside
  the ESC rule system.

Two classification rules prevent the common collapses:

1. **Type inside the model versus type under adoption are recorded
   separately.** A Lean definition modelling a constitutive rule is
   stipulative as code and constitutive only inside the modelled rule
   system or under a hypothetical adopting institution. Since no current
   programme has an adopting institution, no definition may be classified
   constitutive *simpliciter* in a way that implies real statuses or
   rights exist. The registry's form is the model: "constitutive inside
   the ESC rule system; stipulative as a model of any real institution".
2. **Operational and constitutive definitions participate in creating the
   phenomenon** (Section 1): they change behaviour, eligibility and market
   structure. That participation is recorded in fields 12 and 17, not used
   to blur the type boundary. Neither type creates material facts:
   classification as healthy does not make an animal healthy (invariant 2).

**Load-bearing boundary.** Field 4 classifies only definitions whose
change would change the meaning or truth conditions of an entry in the
results inventory (field 5), or change a supplied-versus-derived status
(field 8) or a validity claim (field 6). That is the whole obligation.
Definitions inherited through imports are **not** reclassified in every
specification: they are cited to the registry entry or prior specification
that classifies them once (for example `SAV-s`, `OWN-1`), and the import
cone - which may contain thousands of definitions - is not re-litigated.
If an inherited classification is disputed, or no registry entry or prior
specification classifies an inherited load-bearing definition, that is
recorded as registry debt in field 2, not silently reclassified locally,
because local reclassification is how classifications drift between specs.
Name collisions are load-bearing by definition: where one name denotes two
objects in different versions (`floorRule` in stage 1803 primitives versus
stage 1812 policy; `alpha` as capital exponent versus profit share), both
objects, both types, and the presence or absence of an identification
theorem are recorded.

### 12.3 The 18 fields

```markdown
## Semantic specification
1. Phenomenon: what part of reality is investigated. Check the title
   against the content: a module named for a market, decision or
   government that contains no price formation, no decision procedure or
   no governing institution says so here.
2. Ontologies and relation: a LIST, one entry per ontology present in the
   module (a module may contain several). Each entry: name; registry
   identifier from ONTOLOGY_REGISTRY.md where one exists (e.g. OWN-1,
   SAV-s, CON-1i), otherwise the explicit value
   `UNVERSIONED - registry debt` plus the seed entry the registry needs;
   context of validity; provisional status and alternatives considered.
   Inventing a version tag is prohibited. Registry identifiers are
   retrospective and untagged in Lean source; citing one names the
   coexistence, it does not retroactively version the theorem. Then the
   mandatory relation declaration between the listed ontologies, as a
   structured value, not prose: `single` / `composition` (one ontology's
   theorems applied inside another, named) / `juxtaposition` (placed
   beside each other, no identification theorem, no shared entity or
   path) / `translation` (explicit map with Section 6 loss audit, ledger
   entry cited in field 13) / `partial translation` (map for part of the
   content, loss named) / `decision` (the module records a choice between
   ontologies; field 15 then requires the decision record). Mixed
   relations are declared per pair. The juxtaposition label lives here as
   a field value so the loss ledger can enumerate it, and it must travel
   with every downstream citation.
3. Context: institutional, jurisdictional and temporal circumstances.
   Where none exists, the explicit value `none specified - abstract
   model` is required, with its consequence stated: no institutional
   validity beyond the model's own rules, and no claim about any real
   jurisdiction, institution or period may be drawn from the module.
   Decorative context prose for an abstract model is prohibited.
4. Definitions: exact meaning of each load-bearing definition (boundary
   rule in Section 12.2), classified stipulative / descriptive /
   operational / constitutive by the tests in Section 12.2, with type
   inside the model and type under adoption recorded separately.
   Inherited load-bearing definitions are cited to the registry entry or
   prior specification classifying them, not reclassified. Name
   collisions recorded with identification status.
5. Results inventory: every result the specification is answerable for,
   in three classes, each entry named by theorem and labelled PROVED /
   PARTIAL / OPEN / NEGATIVE (and cryptographic status labels where
   applicable, kept distinct): (a) headline legs - a module may have
   several headlines, and a headline may be a tuple or conjunction whose
   legs belong to different ontologies, in which case each leg is an
   inventory entry and field 2's relation declaration says how they
   relate; (b) auxiliary theorems outside every headline (bridges,
   characterisations, inertness and loss theorems - which may be the
   module's most important results and are not demoted for sitting
   outside the headline); (c) boundary theorems (iff characterisations,
   obstruction and impossibility results delimiting the headlines).
   "The stage is PARTIAL" is not an inventory.
6. Validity domain: material / epistemic / institutional / normative,
   per inventory entry or per grouped leg sharing one validity profile;
   which are established, assumed, supplied, open. Non-collapse applies
   per entry: an auxiliary theorem establishing institutional validity
   does not lend material validity to a headline leg.
7. ROIE layers: layers covered; layers explicitly not covered;
   invariants satisfied by construction versus by absence, named per
   invariant. Satisfied-by-absence is a disclosure, not a pass.
8. Assumptions: what is taken as given; supplied-versus-derived audit per
   load-bearing object; primitives specify rules, not outcomes; a
   supplied outcome field labels the leg PARTIAL and names the missing
   derivation (Section 7.6).
9. Witness: concrete objects satisfying every hypothesis of the inventory
   entries witnessed, with the headline actually applied. The field
   states, per witness theorem, which inventory entries its STATEMENT
   exhibits and which it merely applies inside its proof term; a witness
   statement extracting a subset of the headline it applies internally
   is recorded as exhibiting that subset only. Heterogeneity: at least
   two heterogeneous households/sectors where the claim is about an
   economy with households/sectors; interior values where interiority is
   claimed. Aggregate-ontology clause: where a leg's ontology has no
   households/sectors to heterogenise (an aggregate production function
   beside a household economy, for example), the field says so
   explicitly for that leg rather than silently witnessing heterogeneity
   on the other side of a juxtaposition.
10. NEGATIVEs: typed entries, one per negative result, each stating its
    kind, the theorem, and what it bounds. Kinds:
    (a) dropped-hypothesis - headline fails with one named hypothesis
    dropped, same model;
    (b) definitional-absence - a claimed object or identification does
    not form under the definitions (for example bridge prices that do
    not exist, by `rfl`);
    (c) obstruction-iff - an iff characterisation of exactly when the
    headline or identification can hold, exhibiting the gap;
    (d) inert-parameter - a declared field proved to change no income,
    saving, balance, successor or headline coordinate (Section 7.5);
    (e) translation-loss - information destroyed by a bridge or
    aggregation, exhibited (for example concentrating transfers leaves
    the public balance unchanged while changing individual income);
    (f) cross-ontology restatement - restating a result in the other
    ontology changes its meaning or truth (zero compute giving zero
    Cobb-Douglas output where the linear technology gives positive
    output);
    (g) witness-path failure - a candidate condition fails on the
    witness path/economy, bounding a proposed strengthening.
    Requirements: at least one dropped-hypothesis NEGATIVE, or an
    explicit statement of why that form is vacuous or currently missing
    for this module - a missing dropped-hypothesis NEGATIVE is recorded
    as a gap in the module, and stronger negatives of other kinds
    supplement it without silently discharging it. Inert-parameter and
    translation-loss NEGATIVEs are first-class and mandatory wherever
    they apply: every declared field with no operative consequence, and
    every bridge or aggregation, either carries its NEGATIVE here or is
    recorded as an undisclosed-instrument / unaudited-loss defect.
11. Composition and imports: earlier theorems actually used in proof,
    named by module and theorem, distinguishing three kinds of use -
    theorem applied in a proof term; definition/type/notation used;
    imported but unused. Imported-but-unused modules are listed
    explicitly: an import is not dependence, and an import-graph audit
    that counts it overstates composition. The checking method is
    stated (mechanical extraction from proof terms where the audit
    system provides it; otherwise manual proof-term reading, with date
    and reader) - author memory is not a method. Juxtaposition is
    labelled juxtaposition (field 2) and never counted as composition;
    a conjunction of legs about different tuples is not composition.
12. Representational limitations: what the model fails to capture;
    excluded attributes and who bears the exclusion; cases the
    load-bearing definitions classify wrongly or cannot represent;
    contexts where a different ontology is required (Section 10.4).
13. Translation and loss audit: relation to alternative ontologies;
    for each bridge, juxtaposition or restatement, the
    TRANSLATION_LOSS_LEDGER.md entry cited by identifier (T-001 to T-006
    at v1.1) where one exists, otherwise a new audit in the ledger's
    format (source/target versions, preserved, lost including
    distributional/temporal/relational state, invented, theorem needed
    to upgrade) or the explicit value `no translation - untranslated
    coexistence, debt` matching the registry label.
    Theorem-preservation dispositions per affected theorem (Section 11):
    preserved / preserved under added hypotheses (named) / false under
    the target version (counterexample) / open.
14. Revision procedure (in-model): who, inside the represented
    institution, can challenge or change these definitions,
    classifications or statuses; appeal route for affected parties;
    whether the appeal can actually reverse or remand (Section 9.4).
    Where the model contains no parties - only indices - the explicit
    value `none - absence disclosed` is required, with the consequence:
    contestability inside the model is not established, whatever the
    module's title suggests.
15. Revision procedure (research): who may revise this module's
    definitions, under what evidence, with what downstream re-audit
    (Sections 7.2, 9.7, 11). Standing programme rules may be cited, but
    the module-specific content may not be left to them. Decision
    record: wherever the module records a decision between ontologies
    (field 2 relation `decision`, or adoption of one production,
    saving, viability or contestability ontology over alternatives),
    this field records the alternatives considered, the criteria and
    evidence used, who decided, and the reversal criteria - what proof,
    counterexample or observation would reverse the decision.
    `none - absence disclosed` is permitted only where no such decision
    is recorded and no module-specific procedure exists, and is then a
    disclosed gap, not a completed governance claim.
16. Empirical claim made: the behavioural or material claim, if any,
    that this module asserts about the world, stated so it could fail;
    or the explicit value `none - no empirical claim made`. Accounting
    identities, simplex/clearing/balance theorems and other
    definitionally-true results have no falsifier and no simpler
    competitor as theorems, and none may be invented for them; their
    empirical content, if any, lives in field 17 as adequacy of the
    definitions they use.
17. Representational-adequacy requirements: evidence that would support
    or contradict the representation; revision trigger (what observation
    would force the next ontology version). Falsifier and simpler
    competitor are required only where field 16 asserts a claim or a
    representation-to-world mapping is asserted; where they are
    required, Section 10 standards apply (preregistration, holdouts,
    withdrawn claims stay withdrawn). Scope statement required where a
    form is a device for a special regime (essential compute, log-regime
    saving rate, homogeneous boundary): the regime, what lies outside
    it, and the NEGATIVE or boundary theorem marking the edge.
18. Changed statements: old/new for any restated definition, hypothesis
    or conclusion, with label changes. Three sources are permitted and
    distinguished: (a) revision of a prior specification of this module
    (prior version cited); (b) programme-level restatement the module
    embodies (legacy target versus restated target; undisclosed versus
    disclosed inert field; conflated versus split concept), with the
    governing document cited; (c) label clarification without statement
    change (juxtaposition label added, PARTIAL scope made explicit).
    Where none applies - a first specification with no restatement -
    the explicit value `none - first specification, baseline
    [date]` is recorded, so absence of change is a stated fact rather
    than a missing field. Added theorems sitting outside an unchanged
    headline are recorded here as additions, not passed over because
    the headline did not change.
```

Four tests remain mandatory per stage: positive witness applying the
headline, same-model NEGATIVE dropping one named hypothesis, composition
using earlier results in proof, and hollow audit rejecting conclusions that
are merely a supplied hypothesis, structure field or unfolded definition.
ROIE adds the semantic specification above; it does not replace the tests.
The typed NEGATIVE field (field 10) widens what counts as negative
evidence; it does not retire the dropped-hypothesis test, which is why a
missing one is recorded as a gap rather than replaced by a stronger
negative of another kind.

### 12.4 Disposition of pilot defects D1-D10

| Defect | Disposition in v1.1 |
|---|---|
| D1 registry presupposed, did not exist | Registry now exists (`ONTOLOGY_REGISTRY.md` v0.1, seven seed entries); field 2 requires a registry identifier or `UNVERSIONED - registry debt` with the seed entry named, prohibits invented tags, and states identifiers are retrospective and untagged in source. Debt remains wherever no entry exists; the template now says so instead of inviting plausible numbers. |
| D2 singular ontology version | Field 2 is a list of ontologies, each with its own version/context, plus a mandatory structured relation declaration (`single` / `composition` / `juxtaposition` / `translation` / `partial translation` / `decision`, per pair where mixed). Juxtaposition is a field value the ledger can enumerate. |
| D3 revision procedure conflated two governances | Split into field 14 (in-model) and field 15 (research), each permitting `none - absence disclosed` with its consequence stated; field 15 requires a decision record with reversal criteria wherever a module decides between ontologies. Neither governance is formalised by this split; the absence is now recordable honestly. |
| D4 one headline assumed | Field 5 results inventory (headline legs / auxiliary / boundary, each labelled, multiple headlines and tuple headlines handled leg by leg); field 6 validity per inventory entry or grouped leg; field 9 witness exhibits-versus-applies and the aggregate-ontology heterogeneity clause. |
| D5 one NEGATIVE kind described | Field 10 types seven kinds (dropped-hypothesis, definitional-absence, obstruction-iff, inert-parameter, translation-loss, cross-ontology restatement, witness-path failure); dropped-hypothesis required or its absence recorded as a gap; inert-parameter and translation-loss promoted to first-class mandatory entries, matching Sections 6 and 7.5 and ledger entries T-002/T-003. |
| D6 definition types undefined, depth unbounded | Section 12.2 defines the four types with tests, separates type-in-model from type-under-adoption, and bounds field 4 to load-bearing definitions with inherited definitions cited to the registry/prior spec rather than reclassified; name collisions made load-bearing. |
| D7 empirical field presupposed a behavioural claim | Split into field 16 (empirical claim made, or `none`) and field 17 (adequacy requirements); falsifier/competitor required only where a claim or representation-to-world mapping is asserted; accounting identities assigned no fictitious falsifier; special-regime scope statements required. |
| D8 Context and Changed statements presupposed pre-ROIE content | Field 3 permits `none specified - abstract model` with the no-institutional-validity consequence stated; field 18 permits programme-level restatements and label clarifications, additions outside an unchanged headline, and `none - first specification, baseline [date]`. |
| D9 composition missed import-without-use | Field 11 requires imported-but-unused modules listed explicitly, distinguishes theorem-use from definition/notation-use from unused, and requires the checking method (mechanical proof-term extraction where available, otherwise dated manual proof-term reading) to be stated. Mechanical generation in the audit system does not yet exist; until it does, the manual method and its date are the evidence, and are labelled as such. |
| D10 plan (11 fields) versus specification (16 fields) | Section 12.1: one authoritative list of 18 fields in this section, superseding both; plan documents cite Section 12 rather than re-listing; disagreement is a defect in the re-listing document. |


## 13. Programme mapping (summary)

Detailed audit is maintained alongside this specification. Summary of roles:

| Programme | Primary layers | Establishes | Does not establish |
|---|---|---|---|
| Lean economics | V, IV | Formal consequences under explicit ontologies | Representational adequacy; normative legitimacy |
| ESC Finance | IV, II | Events to recognised states, rights, obligations | Material truth of events |
| Cybernetics / Full Formula | VII, II | Feedback, adaptation, representation detachment | Domain adequacy without tests |
| OWRV | VII, I | Viability under changing conditions | Whose viability, without Layer III/VI choices |
| Access gates 1813-1880 | IV, VI, II | Recognition, classification, appeal, authority | Legitimacy of the rules enforced |
| Zero-knowledge / verifiable AI 1881-1960 | II, IV, VI | Verification without unnecessary disclosure; computation provenance | Input truth; claim support; policy justice |
| Power architecture 1961-2040 | VI, V, III | Distribution, conversion, reproduction of power incl. ontological | A final taxonomy of power |
| Empirical political economy | VII, I, II | Adequacy tests of representations | Proof from data alone |

Known gaps at version 1.1: no programme yet constructs the Layer I-III
object separation (MaterialEntity through OntologyRevision) as shared Lean
types; existing economics state coordinates satisfy several invariants by
absence; definition-revision governance (Layer VI applied to our own
ontology) is specified here but not formalised, and normative validity is
established by no programme; material validity for the economic domain is
unestablished (no programme observes a real productive asset, firm,
household or claim) and the Layer II oracle/input-truth gap is open;
representational-adequacy testing exists for empirical studies but not yet
as a per-module gate for Lean stages; the reflexive-benefit claim remains
withdrawn. Narrowed since v1, as documents only: an ontology registry
exists (v0.1, seven seed entries, retrospective identifiers untagged in
Lean source, six entries UNTRANSLATED COEXISTENCE - DEBT), a
translation/loss ledger exists (six entries, T-001 to T-006, in the
required audit format), and the Section 12 template can now be filled
honestly for pre-ROIE modules (defects D1-D10 fixed structurally). None of
the three is yet a mechanism: no module carries a version tag, most
coexisting versions have no translation object, and no audit-system check
yet generates composition or registry closures mechanically. These gaps are
OPEN, labelled, and block stage-expansion claims that depend on them.

## 14. Standing rules inherited

This specification sits above, and does not waive, existing programme rules:
honest PROVED/PARTIAL/OPEN/NEGATIVE labels from the Lean itself; reuse of the
existing base by import and composition, duplicates becoming bridges or
dropped; one owner per workstream; publish only after green full build, zero
errors, zero formal warnings, axiom audit, verify/check, manifest and docs
sync, identity verification, and DOI read-back; commits as Shehzad Ahmed only
with no AI mention in commits or repository files. Engineering completion
and economic-theory completion remain separate finish lines, and both are now
subordinate to the ontological question: a green release of an inadequate
representation is engineering success and research PARTIAL, stated as both.

---

## Appendix A. Programme mapping audit (2026-12-18)

Read-only audit conducted in parallel with this specification. Evidence
caveat: predecessor ROIE files in this folder are condensed indexes stating
"full chat governs"; the six invariants file is complete. Mapping below is
grounded in those indexes, canonical-semantics and closure-blocker files,
and recorded programme history. Unverified governing-chat detail is not
claimed here.

**v1.1 addendum (2026-12-18).** This appendix is preserved as the v1 audit
record; its findings are not rewritten. Three of its "does not exist"
findings have since narrowed, as documents rather than mechanisms, and the
appendix must be read with these corrections: A.2.3 - an ontology registry
now exists (`ONTOLOGY_REGISTRY.md` v0.1, seven seed entries, retrospective
identifiers, six UNTRANSLATED COEXISTENCE - DEBT), but versioning is not
tagged in Lean source and entity-identity persistence is still not
constructed; A.2.6 - a translation/loss ledger now exists (six entries,
T-001 to T-006, required audit format), but translation as a general
mechanism still does not, and most registry coexistence has no translation
object; the Section 12 template defects D1-D10 found by the 1810-1812
pilot are fixed structurally in v1.1. A.2.1 (material validity
unestablished), A.2.2 (oracle/input-truth gap), A.2.4 (meta-governance
specified, not formalised; normative validity absent) and A.2.5
(reflexive-benefit claim withdrawn) stand unchanged.

### A.1 Mapping table

| Programme (honest status) | Primary layers | Can establish | Cannot establish | Key non-collapse risk | Version/translation need |
|---|---|---|---|---|---|
| Lean economics, stages to 1812, 0/2/10, gate CI140 green, main v2.35/1784, PARTIAL | V; IV; III as frozen types; I only modelled | Institutional-formal and epistemic-formal validity; conditional in-model feasibility; NEGATIVE bounds | Material validity in world; normative legitimacy; representational adequacy | Formal closure read as economic truth; supplied read as derived; kappa/s_eq semantic drift | Ontology-version tag per stage; loss audit between stage vintages; supplied-m theorems do not translate to derived-ledger m without re-proof |
| ESC Finance, PARTIAL | IV; V; II secondary | Institutional claim lifecycle under ESC rules | Material existence/condition of asset; event truth; normative validity of interest-free finance | Claim-asset collapse; event-oracle collapse | Contract-schema versioning independent of economic ontology; claim identity persistence across versions |
| Cybernetics / Full Formula / Shehzad Equation, skeleton complete, PARTIAL as science | VII; III; VI secondary | Conditional dynamics given S, Gamma, T, kernel, buffer, valuation, delay; NEGATIVEs | Material validity at any scale until measured; viability as desirability; consciousness claims | Scale-collapse; viability-to-goodness collapse; ultimate predictive test not yet passed | State-schema version per domain face; Gamma version part of state identity |
| OWRV viability, audit exact, consolidation stopped | III/V boundary; VII secondary | Epistemic-formal kernel results with clean audit trail | Material survival; normative legitimacy; adequacy for specific system; ports as original contribution | Kernel-world collapse; provenance collapse | Viability claim cites state ontology, Gamma version, horizon; bridges are translation objects |
| Power architecture 1961-2040, planned | VI; IV, II, I; VII | When built: institutional and epistemic-formal legibility, conversion pathways, NEGATIVEs | Material magnitude; normative legitimacy; taxonomy validity before empirical capstone | Taxonomy reification; pathway existence read as exercised rate | Version 16-domain ontology from first stage; declare unit or ordinal-only per domain |
| Access gates 1813-1880, planned | IV; VI; V; II | Institutional validity: status via explicit rule, appeal, separation | Material existence/condition; evidence truth; legitimacy of criteria | Recognition-reality collapse; procedure-legitimacy collapse; gate statistics as population statistics | Recognition-rule and classification version travel with every status; grandfathering semantics |
| Zero-knowledge / verifiable AI 1881-1960, planned | II; IV; VI secondary | Narrow epistemic validity: predicate/computation over committed inputs under soundness assumptions; credential status | Input truth; holder condition; criteria legitimacy; AI output truth or fairness | Proof-truth collapse; privacy read as absence of power asymmetry | Proof meaningful only against predicate, schema and revocation epoch versions; confidential translation loss audit unsolved |
| TEER, programme centre, PARTIAL as theory | V, VII; IV; aspires III | Regime comparison and reproduction conditions under matched assumptions | Material validity; regime blessing; reproduction as established centre | Umbrella collapse; regime-collapse quoting results across regimes | Regime plus ontology tag on every claim; TEER vocabulary version cited downstream |
| Empirical studies 1-106, memory/reflexive claims withdrawn, stopped | I, II; VII as tested/falsified | Bounded material/epistemic validity and NEGATIVE material validity | Institutional or normative validity; generality beyond measured systems | Simulation-world collapse; withdrawn-claim resurrection via Layer VII language | Operational-definition versions; same name in simulation and real data is different ontology until translation registered |
| Governance / P9 contestability, PARTIAL | VI; IV; V | Institutional-formal cap preservation given enforcement; asset control not system control NEGATIVE | Legitimacy of cap; actual power dispersion; real gatekeeper facts | Cap-contestability collapse; enforcement-oracle collapse | Cap and contestability-measure versions cited wherever claimed |

### A.2 Gaps no programme covers

1. **Layer I material reality is thinnest.** Only empirical studies 101-106
   touch measured material systems, in biological/proxy domains. No
   programme observes a real productive asset, firm, household or claim in
   the economic domain. Material validity for the economy is unestablished,
   not merely PARTIAL.
2. **Layer II oracle gap.** ZK proves computation over committed inputs,
   gates process submitted evidence, ESC records events. Nobody owns input
   truth: sensing, attestation of material condition, measurement error,
   adversarial evidence. Blocked organ-quantity measurement is the same gap
   in another domain.
3. **Layer III ROIE itself.** No registry, versioning scheme,
   entity-identity persistence rule or loss-audit format exists yet.
   [v1.1: registry and loss-ledger documents now exist; see addendum
   above. Entity-identity persistence and in-source versioning still do
   not.] Lean
   types are one frozen ontology; power taxonomy and TEER vocabulary are
   unversioned. This specification is load-bearing, not decorative.
4. **Layer VI meta-governance.** Who may bump an ontology version, migrate
   statuses, adjudicate translation disputes or retire a category, with what
   legitimacy, is specified in Section 9 but formalised nowhere. Normative
   validity is established by no programme; every normative commitment is
   currently a premise.
5. **Layer VII claimed more than covered.** Reflexive-benefit claim is
   withdrawn empirically; no longitudinal institutional-evolution dataset
   exists. Layer VII is a formal grammar plus NEGATIVEs, not evidenced
   dynamics.
6. **Translation/loss audit universally absent as mechanism.** Every
   programme needs it; none implements it. Confidential cross-institution
   translation is the hardest instance.

### A.3 Overlap and duplication risks

- Lean economics, ESC, TEER and governance/P9 are substantially the same
  stages viewed four ways. Count evidence once, label the view.
- TEER and Full Formula both claim whole-system scope. State their relation
  explicitly or Layer V/VII claims duplicate without translation.
- Five viability notions (OWRV kernel, Lean viability/TVC, Full Formula
  kernel/buffer, access-gate viability theorem, P9 viability difference)
  need one semantic version with named variants.
- P9 claim conversion, access gates and power stages cover the same
  lifecycle. Planned stages reuse, never re-derive.
- ZK eligibility/appeal duplicates access-gate structure. Specify ZK as
  Layer II evidence under Layer IV gates, once.
- ESC appears in core Lean, post-wage and ZK finance stages. One ESC schema
  version governs all three.
- Power empirical capstone reuses studies 1-106 protocol, including
  preregistration and withdrawal discipline.
- Contestability appears as scalar cap, retained empirical signature and
  power distribution measures. Plan translation before richer measures
  supersede the cap.

### A.4 Bottom line

Portfolio strength is institutional validity and epistemic-formal validity.
Material validity is thin and partly falsified; normative validity is
absent. Non-collapse discipline is the difference between what has been
earned (0 closed-conditional, 2 NEGATIVE-bounded, 10 PARTIAL; memory and
reflexive claims withdrawn) and what umbrella language could accidentally
claim. Semantic versioning with loss-audited translation protects all four
validities at once, does not exist yet [v1.1: registry/ledger documents and
the fixed template now exist; the mechanism still does not - see addendum
above], and is Layer III/VI work prior to or alongside any resumed stage
expansion.
