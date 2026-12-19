# Translation / loss ledger - Workstream 3

> Status sync 2026-12-19: main is at `a707b8a` through Stage 1820
> (main CI run 50444603887 SUCCESS; manifest 1,668 modules / 15,179
> audited declarations / latest_stage 1820; counts 0 closed-conditional /
> 2 NEGATIVE-bounded / 10 PARTIAL; no tag, release or publish). Stages
> 1785-1820 are merged to main; the branch-state and frozen-1813/1814
> statements below are the historical record at preparation time and are
> superseded by this sync. Stages 1821-1880 (Phases B-J, all PARTIAL)
> are merged to main by fast-forward from `closure-phases-b-j`, with
> overlap audits in this directory; no tag, release, publish or Zenodo.

Prepared 2026-12-18 (Asia/Dhaka) under ROIE Specification v1
(`ROIE_SPECIFICATION.md` §6 Translation and information loss, §11 Theorem
preservation across semantic revision, §7.5 inert parameters, §12 semantic
specification) and Workstream 3 of `~/workspace/proactivity/ROIE_NEXT_WORK_PLAN.md`.

Scope and non-claims:

- Documentation/audit only. No repository edits, no new Lean stages, no
  merge, tag, release or publication. Stages 1813/1814 remain frozen and
  were not read or used for this ledger.
- Branch context as recorded in the plan: stages 1785–1812, residual counts
  0 closed-conditional / 2 NEGATIVE-bounded / 10 PARTIAL. Nothing in this
  ledger upgrades any count or label.
- Evidence read: ROIE Specification §6/§11 (and §5/§7/§12 as they bear on
  §6/§11), the proactivity plan, stage notes and Lean for 1811 and 1812 in
  `repo-feature/` (`docs/stages/1811_ProductionSavingDecision1811.md`,
  `formal/ProductionSavingDecision1811.lean`,
  `docs/stages/1812_GovernmentPolicyConditioned1812.md`,
  `formal/GovernmentPolicyConditioned1812.lean`), the Stage 1398 note
  (`docs/stages/1398_EndogenousFiscalAndLevySystem.md`), and, for the three
  additional proved cases, Stage 1791 kappa audit note and Lean header/
  theorem inventory, Stage 1804 `CanonicalBridge1804.lean`, Stage 1807 note,
  `GOVERNING_SPEC_KAPPA_SEMANTIC.md`, and the Stage 1167 / Stage 1803
  production definitions. Compile/CI status is taken from those notes and
  the plan; it was not re-run for this ledger. The local `repo-feature`
  checkout read here is at `104f479`; the plan records remote head
  `3d24776`. This ledger makes no claim about their relation.
- Version identifiers below (for example `PROD-CD-1167`) are ledger-local
  names for the exact stage/module semantics cited. They are not yet
  ontology-registry versions: Workstream 1 (registry) does not exist yet,
  and §5/§11 versioning is precisely the missing mechanism. When the
  registry lands, each identifier here should be replaced by, or mapped to,
  a registry entry with context of validity, definition type, dependents,
  revision authority and contestation route. Until then, citing the stage
  and module is the version.

How to read each entry (§6 audit + §11 disposition):

- **Source / target version**: the two semantics, named by stage/module.
  Direction matters; several entries are one-way embeddings or failed
  identifications, not equivalences.
- **Preserved**: concepts, attributes, relationships and theorems that
  demonstrably survive, with the proving theorem named.
- **Lost**: merged, split, dropped or fixed-to-a-value content, including
  distributional/temporal/relational state. Where a NEGATIVE exhibits the
  loss, it is named; §6 requires that, not optional colour.
- **Invented**: content present in the target (or in the juxtaposition)
  with no source counterpart, including semantic suggestion carried only
  by a reused name. Invented is not automatically wrong; undisclosed
  invention presented as preservation is.
- **Theorem needed to upgrade**: the exact statement whose proof would
  turn juxtaposition/lossy bridge into translation, or the reason no such
  theorem exists for the universal claim and a restricted/redefined
  version is required instead.
- **Label / disposition**: current honest label, and the §11 disposition
  per affected theorem: preserved; preserved under added hypotheses
  (named); false under the target version (counterexample exhibited); or
  open under the target version.

Summary:

| ID | Case | Kind | Label | §11 disposition (headline) |
|---|---|---|---|---|
| T-001 | 1811 Cobb–Douglas beside 1803 linear successor economy | Juxtaposition, not translation | PARTIAL | Universal identification **false** (zero-compute NEGATIVE); restricted migration **open** |
| T-002 | 1812 fiscal bridge from 1398 | Partial, lossy translation (one identity composed) | PARTIAL | Balance identity **preserved under added hypotheses** (fixed values); distributional identification **false**; other 1398 theorems **open / not claimed** |
| T-003 | 1812 `Policy.floorRule` | Declared-but-not-operational parameter (template) | NEGATIVE (inertness) inside PARTIAL stage | Operational-floor claim **false** under current version; connected rule **open** under revision |
| T-004 | Kappa semantic split (1791) | Disambiguation of a conflated field | PARTIAL, NEGATIVE-bounded legs | Old common-`c` form **false** heterogeneous; preserved only **under homogeneity / income-proportionality**; downstream re-audit **open** |
| T-005 | Legacy `s_eq` to restated Strong target (1807, used 1811) | Restatement dropping one scalar equation | PARTIAL | Restated ⇒ legacy **false** (witness); `s_eq` **preserved as exact gap iff**; derivation of `s_eq` **open** |
| T-006 | ESC book stock vs successor base (1804/1807) | Valuation/timing identification failure | PARTIAL, NEGATIVE-bounded leg | Universal identification **false** (witness `2 ≠ 7/4`); equality **preserved under** `EscLegacyCondition`; economic valuation bridge **open** |

---

## T-001 - Stage 1811: Cobb–Douglas factor prices beside the Stage 1803 successor economy

- **Source version**: `PROD-CD-1167` - Stage 1167
  `ComputeAugmentedProduction`: `Y A α γ K L C = A * K^α * L^(1-α-γ) * C^γ`,
  factor prices `rentC`, `wageC`, `rC` as marginal products.
- **Target version (intended)**: `ECON-LIN-1803` - Stage 1803
  `ConstructiveDatedEconomy1803` dated economy: linear output
  `output = shock t * (techA * K + techAc * Kc)`, `labour = card I`,
  `wage = (1 - alpha) * output / labour`, `profit = alpha * output`, and
  the derived income / saving / claim-price / ownership-successor
  functions built on them, as packaged through Stages 1807–1810.
- **Actual relation in Stage 1811**: none proved. `headline_PARTIAL` in
  `ProductionSavingDecision1811.lean` is a conjunction whose Cobb–Douglas
  legs (positive factor prices, Euler exhaustion
  `rentC*K + wageC*L + rC*Kc = productionOutput`, wage as labour
  derivative) quantify over free scalars `A alpha gamma K L Kc`, while its
  Stage 1803 legs (interior hours not a firm optimum at positive wage,
  restated target at the witness, legacy `s_eq` failing, Euler candidate
  iff income growth) quantify over `DatedPrimitives`/`DatedState`. No
  hypothesis or conclusion identifies the two tuples. The stage note and
  Lean header already label this correctly: "Juxtaposition, not
  integration". This entry is the §6 loss audit for that label.

**Preserved**

- Within each representation, its own theorems, by composition only:
  Stage 1167 `prices_pos`, `euler_augmented`, `hasDerivAt_L` on the
  Cobb–Douglas side; Stage 1808 `interior_hours_not_optimum`, Stage 1807
  `legacy_not_restated`, Stage 1809 `euler_claimPrice_iff` on the
  Stage 1803 side.
- Concept labels only: "output", "wage", capital `K`, compute capital
  (`Kc`/`C`). No numerical coordinate is preserved across the seam: at
  the respective witnesses Cobb–Douglas output is `2` (factor payments
  `1`, `1/2`, `1/2` at `A=1, alpha=1/2, gamma=1/4, K=Kc=1, L=16`) while
  Stage 1803 witness output is `3` and witness wage `3/4`. The witnesses
  are different economies, and the headline does not claim otherwise.

**Lost (source → target) / no counterpart**

- Essentiality of every input: Cobb–Douglas output is `0` at zero compute
  (`no_compute_no_output`; Stage 1811 `restatement_NEGATIVE`:
  `productionOutput 1 (1/2) (1/4) 1 16 0 = 0`) where the linear witness
  output is `3`. This is the §6-required NEGATIVE: the restatement
  changes the economy; it is not a reinterpretation of the linear
  definitions.
- Labour as a production input with a marginal product. Stage 1803
  labour is absent from production (`labour = card I` is a headcount
  divisor for the wage), its marginal product is zero, and interior
  hours are not a firm optimum at a positive wage. Cobb–Douglas `L` is a
  free positive scalar (`L = 16` at the witness) with no relation to
  `card I`, hours, or any household.
- Factor-price structure: three marginal-product prices and Euler
  exhaustion of output have no Stage 1803 counterpart, where the wage
  bill / profit split is the fixed share rule `(1-alpha)` / `alpha` of
  output, not a derivative condition. Conversely, firm quantity choice
  and entry optimisation under Cobb–Douglas are not claimed.
- Exponents and returns structure (`alpha`, `gamma`, labour exponent
  `1-alpha-gamma`) versus linear technology coefficients
  (`techA`, `techAc`) and the dated `shock t`: no mapping is defined.

**Lost (target → source) / no counterpart**

- The entire successor economy: income ledger (dividend, endowment,
  wage), derived log-regime saving, claim price, goods investment split,
  ownership successor shares, retained earnings, depreciation
  (`delta`, `deltaC`), sector/entry/contestability legs. None is defined
  from Cobb–Douglas output or factor payments in Stage 1811.
- Temporal state: Stage 1803 objects are dated (`t`, state `z`,
  successor state); Cobb–Douglas legs are atemporal scalar identities.
  Any path, viability or TVC statement therefore has nothing to attach
  to on the Cobb–Douglas side.

**Invented**

- The appearance of one production economy, created by conjunction in a
  single headline package. The stage discloses this; any downstream
  citation that drops the juxtaposition label invents the integration.
- Name reuse with changed meaning (§7.2): `alpha` is the capital
  exponent in `PROD-CD-1167` and the profit share in `ECON-LIN-1803`;
  `wageC` (marginal product) versus `wage` (share rule per head);
  `productionOutput` is a Stage 1811 alias for `Y`, not the Stage 1803
  `output`. `gamma` and `A` have no Stage 1803 fields at all.
- Free choice of the Cobb–Douglas tuple independent of primitives/state:
  nothing forces `K`, `Kc` to be the state's capitals, so even the
  shared labels are not yet shared entities (§6: "no shared entity or
  path").

**Theorem needed to upgrade**

A migration/identification theorem, which cannot be a universal
equivalence of the two production functions - `restatement_NEGATIVE`
already falsifies that at zero compute. The upgrade is therefore a
semantic revision (§11), one of:

1. **Redefined successor economy (new version)**: define dated output,
   wage, profit, income, saving, claim price and successor from
   Cobb–Douglas production at the state's `(K, Kc)` and an explicit
   labour aggregate, then re-prove (or honestly re-label) budget, goods
   accounting, clearing, household optimum, successor claim accounting
   and the restated target under the new definitions, with witness and
   NEGATIVE. Old Stage 1803 theorems remain theorems about
   `ECON-LIN-1803` (§11.1); each gets a recorded disposition.
2. **Restricted partial translation**: a defined map from a stated
   subdomain (for example `K, Kc > 0`, specified labour aggregate,
   parameter identification `A/alpha/gamma` from primitives) to
   Cobb–Douglas inputs, proving which coordinates correspond
   (output/wage/factor payments equal named Stage 1803 coordinates, or
   differ by a proved formula) and which conclusions survive, with the
   boundary (zero compute, zero labour) exhibited by NEGATIVE.

Either form must state the fate of essentiality, the share-rule wage,
and `alpha`'s two meanings. Parameter fitting to make witness numbers
coincide is explicitly not the upgrade (Stage 1811 decision: legacy
`s_eq` is likewise not parameter-fitted; see T-005).

**Label / disposition**

- Stage label: PARTIAL, counts unchanged. Relation label:
  **juxtaposition, not translation** (§6).
- §11: universal identification of the two production ontologies is
  **false under the target version** (counterexample:
  `restatement_NEGATIVE`). Factor-price/exhaustion theorems are
  **preserved** as `PROD-CD-1167` results and **open** as statements
  about the successor economy. Successor-economy theorems are
  **preserved** as `ECON-LIN-1803` results and **open** under any
  Cobb–Douglas revision until form (1) or (2) is proved.

---

## T-002 - Stage 1812: fiscal bridge from Stage 1398

- **Source version**: `FISCAL-1398` - Stage 1398
  `EndogenousFiscalAndLevySystem`: levy base/rate, compliance, collection
  cost, transfers, infrastructure, upkeep, reserve stock/target/minimum,
  two incomes with exemption, surcharge base/rate, output with spending
  cap rate, shock, base erosion, transfer commitment; net revenue
  `(1 - collectionCost) * compliance * rate * base`, balance = net −
  transfers − infrastructure − upkeep, next reserve = reserve + balance.
- **Target version**: `POLICY-1812` - Stage 1812
  `GovernmentPolicyConditioned1812`: externally specified `Policy`
  (tax rate, per-holder transfer function, public investment,
  `floorRule` - see T-003) and `PublicState` (`Kg`, `Rg`) layered on the
  Stage 1803 state; disposable income `(1 - taxRate) * income i +
  transfer i`, derived log-regime saving/consumption on disposable
  income, `taxRevenue = taxRate * ∑ i, income i`,
  `publicBalance = taxRevenue − ∑ i, transfer i − publicInvestment`,
  public successor depreciating `Kg` and adding the balance to `Rg`.
- **Actual relation**: a one-way embedding of the target into a single
  point of the source space. `fiscal_balance_bridge` constructs a
  Stage 1398 record from the Stage 1812 policy/state and proves its
  `budgetBalance` equals `publicBalance`, composing Stage 1398
  `budget_balance_identity`. This is real composition for exactly one
  identity, and a partial, lossy translation of fiscal systems - the
  stage note's "fiscal loss audit" already says so; this entry itemises
  it.

**Preserved**

- The budget-balance identity, exactly, at the constructed record:
  tax base `= ∑ i, income i`, levy rate `= taxRate`, transfers
  `= ∑ i, transfer i`, infrastructure spending `= publicInvestment`,
  reserve stock `= Rg`. No borrowing/interest term on either side.
- Household-side legs are Stage 1812's own (budget, log optimum
  composing Stage 1786 `log_optimum`, aggregate disposable identity,
  public successor accounting), proved at the same Stage 1803 state and
  specified policy; witness tax revenue `9/20`, balance `0`, `Kg`
  successor `5/4`, reserves unchanged at `1`.
- The no-borrowing NEGATIVE discipline carries over in target form:
  `unfunded_policy_NEGATIVE` (zero tax, positive transfers/investment:
  balance `−9/20`, reserves fall to `11/20`).

**Lost - fixed to make the translation go through (§6)**

The bridge record fixes, with no target counterpart:

- `complianceRate = 1` (full compliance);
- `collectionCostRate = 0`, `publicUpkeep = 0`, `exemption = 0`,
  `surchargeBase = 0`, `surchargeRate = 0`, `shockSize = 0`,
  `baseErosionRate = 0`, `spendingCapRate = 0`, `minimumReserve = 0`;
- `income1 = income2 = 0`: Stage 1398's two-income incidence structure
  (progressive levy above exemption, post-levy gap, net
  recipient/contributor signs) is not represented; Stage 1812 tax is a
  flat rate on each holder's Stage 1803 income with no exemption.

Consequently Stage 1398 theorems about compliance/collection,
exemption incidence, surcharge, spending cap, shock absorption, base
erosion (including its NEGATIVEs), required/endogenous rate adjustment,
reserve target/minimum and intertemporal solvency are **not** results
about `POLICY-1812`. Only `budget_balance_identity` is composed.

**Lost - distributional state (proved)**

- `publicBalance_aggregate_only`: public balance depends on transfers
  only through `∑ i, transfer i`. `fiscal_aggregate_loss_NEGATIVE`:
  concentrating both witness transfers on holder `0` (`1/5` to holder
  `0`, `0` to holder `1`, versus `1/10` each) leaves public balance at
  `0` while holder `0` disposable income rises by `1/10`. Aggregate
  balance does not identify who received what - the exact §6 example.
  The bridge carries only the aggregate into Stage 1398, so any
  distributional conclusion drawn from the bridged balance alone is
  unsupported. (Stage 1812 itself retains the per-holder transfer
  function; the loss is in the translation, and in any balance-only
  summary of the target.)
- Temporal/relational state: Stage 1398 reserve dynamics, target gap
  and shock absorption over time versus Stage 1812's one-step public
  successor; policy feedback into production, prices, entry or
  ownership is absent on the target side (Model A specified policy
  only, no endogenous policy choice, no firm response).

**Invented**

- `reserveTarget := Rg` and `transferCommitment := ∑ i, transfer i` in
  the bridge record: values manufactured to fill source fields, not
  derived from any target rule. `output := output par t z` is carried
  with `spendingCapRate = 0`, so the cap leg is present in form and
  inert in effect at the bridge point.
- Identification of `publicInvestment` with Stage 1398 infrastructure
  spending, while the target additionally gives it public-capital
  accumulation semantics (`Kg` successor) that the source does not
  have; and of the full sum of Stage 1803 incomes with the levy base
  (no exemption, no erosion, full compliance - see Lost).
- Any reading of the bridge as fiscal-system equivalence, or of
  accounting integrity as representational adequacy for compliance,
  collection, upkeep, exemption, surcharge, shock, erosion or
  distribution. The stage note explicitly refuses this reading.

**Theorem needed to upgrade**

A generalised bridge, in increasing strength:

1. **Parameterised balance bridge**: extend `Policy` (or the bridge)
   with compliance, collection cost, upkeep, exemption, surcharge,
   shock and erosion as explicit rule parameters, redefine net tax
   revenue and disposable income accordingly, and prove
   `budgetBalance (bridge …) = publicBalance` for all parameter values,
   not only at `1/0` fixings - with NEGATIVEs showing each parameter
   actually moves the balance (otherwise it is a T-003 inert field).
2. **Distributional refinement**: a bridge retaining the transfer
   vector (and per-holder levy incidence above exemption), proving
   per-holder disposable-income correspondence, so that equal bridged
   states imply equal distributional state - or a proved statement of
   exactly which distributional statistics survive.
3. **Theorem-by-theorem preservation**: for each Stage 1398 headline
   leg claimed for the target (required rate, endogenous adjustment,
   reserve solvency/target, cap, shock absorption), a proof under
   named hypotheses in `POLICY-1812` terms, per §11.3. Unclaimed legs
   stay listed as open, not silently inherited.

**Label / disposition**

- Stage label: PARTIAL, counts unchanged. Relation label: **partial,
  lossy translation** (one identity composed), not equivalence and not
  mere juxtaposition.
- §11: balance identity **preserved under added hypotheses** (the
  `1/0` fixings above, named). Distributional identification from
  aggregate balance **false** (counterexample:
  `fiscal_aggregate_loss_NEGATIVE`). All other Stage 1398 fiscal
  theorems **open / not claimed** under `POLICY-1812`.

---

## T-003 - Template: declared but not operational (`Policy.floorRule`, Stage 1812)

This entry is the reusable template §7.5 requires: "A declared field
with no operative consequence is an inert parameter. It must either be
proved inert by an explicit NEGATIVE …, be removed or renamed, or be
connected through an explicit rule."

- **Source version**: `POLICY-1812` declaration - `Policy.floorRule : ℝ`,
  described in the Lean header as the "contestability floor rule" of the
  policy vector; witness value `1/8`.
- **Target version (intended)**: an operational contestability control -
  an ownership cap / floor constraint on shares, a restriction on
  admissible policies or successors, or a successor invariant.
- **Actual relation**: none. No definition in Stage 1812 reads
  `floorRule`.

**Preserved**

- The field itself and its witness value; the rest of the policy vector
  (tax rate, transfers, public investment) is operational and unaffected.

**Lost / never connected**

- Every intended consequence: feasible set, disposable income, saving,
  consumption, tax revenue, public balance and public successor are all
  unchanged under arbitrary replacement of the field -
  `floorRule_inert_NEGATIVE` proves all six invariances for any `r`,
  by `rfl`. A declared floor is therefore not evidence of
  contestability enforcement, an ownership cap, or a successor
  invariant, however it is set (§7.5; recognition of a policy parameter
  does not establish its institutional effect).

**Invented**

- Semantic suggestion by name alone. Note the cross-version trap:
  Stage 1804 `ContestCondition` uses a *different* field,
  `DatedPrimitives.floorRule`, as a cap `x i ≤ 1 - floorRule`, and the
  canonical bridge carries `floor := par.floorRule`. Stage 1812
  `Policy.floorRule` is not identified with `par.floorRule` by any
  theorem, so importing the Stage 1804 cap meaning into Stage 1812 by
  name resemblance invents a connection. Same name, two objects, no
  translation - exactly the §7.2 failure mode.

**Theorem needed to upgrade** (connect, rename, or remove - pick one
and record it)

- **Connect**: define the operational rule (for example: admissible
  policies must satisfy a stated bound; or successor shares are
  projected/capped so `∀ i, (successor …).x i ≤ 1 - floorRule`; or
  `Policy.floorRule = par.floorRule` with the Stage 1804
  `ContestCondition` composed at the same state), prove the witness
  satisfies it, and prove a NEGATIVE in which the floor binds -
  changing it changes some income, share or successor. A rule that
  never binds at any witness is still inert in effect.
- **Rename**: to a name carrying no operational suggestion (declared
  placeholder), with the disclosure retained.
- **Remove**: delete the field; downstream statements re-audited.

**Template checklist for any future declared field**

1. Grep/read every definition for actual use of the field (not its
   docstring).
2. If unused or consequence-free: prove the invariance NEGATIVE over
   income, saving, balance, successor and every headline coordinate,
   as `floorRule_inert_NEGATIVE` does.
3. Disclose in the stage note: declared only, not operational, what it
   is not evidence of.
4. Check name collisions with fields in other versions; state
   identification or non-identification explicitly.
5. Record disposition (connect / rename / remove) with owner and date;
   undisclosed inert instruments violate the specification.

**Label / disposition**

- Inertness: **NEGATIVE, proved**. Stage remains PARTIAL.
- §11: the operational-floor claim is **false under the current
  version** (counterexample: arbitrary `r`, all coordinates invariant).
  A connected floor is **open** under a revised version, requiring the
  connect-theorem above plus witness/NEGATIVE under the new semantics.

---

## T-004 - Kappa semantic split (Stage 1791; governing spec `GOVERNING_SPEC_KAPPA_SEMANTIC.md`)

- **Source version**: canonical `kappaS` field as used pre-split -
  one object conflating consumption saving rate, issuance saving amount
  and successor ownership weight (`saveStep`), with an old common-`c`
  proportionality leg (`OldKappaLegs`).
- **Target version**: split semantics adopted Stage 1791: `beta_i`
  patience (supplied primitive); `s_i,t` actual saving rate derived
  from the exact household problem (log-regime candidate
  `s_i = beta_i/(1+beta_i)` only in that regime); `a_i,t = s_i,t * y_i,t`
  saved amount; `omega_i,t = a_i,t / ∑ a` allocation weight (positive
  total; zero total separate, no division by zero); successor by
  explicit stock-flow issuance (existing stock retained, new issuance
  allocated `lam` by saving amounts and `1-lam` equally), `omega` not
  the whole transition.

**Preserved**

- The homogeneous boundary: `homogeneous_boundary` (common beta,
  `kappa_norm = n * beta/(1+beta)` form) and the ratio law in the
  candidate regime, `log_saving_rate_ratio`
  (`s_i/s_j = (beta_i/beta_j) * ((1+beta_j)/(1+beta_i))`).
- `saveStep = omega` under the added hypothesis of income-proportional
  shares (`saveStep_eq_ownershipWeight_of_income_proportional`).
- Post-issuance share accounting under the split
  (`postIssuanceShares_sum`, `_zero_saving`, `_decomposition`), and the
  Stage 1804 bridge assignment `kappaS := saveRate` as one explicit,
  named identification (see also T-005/T-006 for that bridge's other
  obstructions).

**Lost**

- The single-field convenience and every theorem that needed it:
  common-`c` proportionality (`kappa = c * beta` together with
  `kappa = beta/(1+beta)` forces all beta equal -
  `common_c_forced`, `foc_old_forces_homogeneous`), `saveStep = omega`
  in general (`saveStep_conflation_NEGATIVE`: income not proportional
  to shares), `omega` as the entire successor transition
  (`omega_not_transition_NEGATIVE`: existing stock dominates), and
  regime-free use of `beta/(1+beta)` (`log_regime_conflation_NEGATIVE`;
  log-wealth rate, CRRA rate `(beta R^(1-sigma))^(1/sigma)` and
  no-borrowing corner are distinct regimes - Stages 1178/1183 in the
  re-audit list).
- Heterogeneous witness arithmetic that the old form cannot express:
  beta `1/2, 1/4` gives rates `1/3, 1/5`, rate/patience ratios `2/3,
  4/5` (`governing_heterogeneous_witness`).

**Invented**

- Nothing in the split itself - it is disambiguation. Invention would
  be: applying the log-regime candidate rate universally; reading
  `omega` as post-issuance shares; or silently reusing `kappaS` in a
  downstream stage without stating which split object it now denotes.
  The canonical gate exists to block exactly this: no `kappaS`
  replacement until every use is assigned a distinct object,
  derivation/status, and downstream check.

**Theorem needed to upgrade**

Per-use-site translation, not one theorem: for each downstream
occurrence of `kappaS`/`saveStep` (re-audit list includes 1257, 1318,
1630/1668 identification scale fibre, 1770–1779), a recorded assignment
to `beta` / `s` / `a` / `omega` / stock-flow issuance with the affected
theorems re-proved, preserved-under-hypotheses, or labelled false/open
per §11.3; plus same-economy identification (exact primitives,
populations, state, successor, income, price, initial condition),
which Stage 1791 records as not yet identified. Supplied-outcome uses
remain PARTIAL.

**Label / disposition**

- Stage label: PARTIAL; obstruction legs NEGATIVE-bounded.
- §11: old common-`c` formulation **false** under heterogeneous beta
  (`heterogeneous_old_kappa_NEGATIVE`); preserved only **under
  homogeneity**, and `saveStep = omega` only **under
  income-proportionality**; downstream translation **open** until the
  per-use-site re-audit is complete.

---

## T-005 - Legacy `s_eq` to restated Strong target (Stage 1807, decision used in 1811)

- **Source version**: legacy/canonical target - canonical
  `DateEquilibrium` via Stage 1804 bridge, including `SEqCondition`:
  `(1-delta) * K + aggregateSaving = (∑ i, beta i * x i) *
  ((1-delta) * K + dividend + retained)`.
- **Target version**: `RestatedStrongTarget` (Stage 1807) - conjunction
  of derived legs only (budget, goods accounting, claim clearing,
  sector sum, ESC stock-flow, successor claim accounting, household log
  optimum), with no legacy `s_eq`, no ESC book-stock identification
  (T-006), no supplied outcome field. Stage 1811 adopts this as the
  target predicate and refuses to parameter-fit `s_eq`.

**Preserved**

- Every derived leg, proved for every dated state in the explicit
  nonzero domain (`restated_target_PARTIAL`, `witness_restated`:
  `S = 3/4`, `ph = 1/2`, `escBase = 7/4`, `escPost = 5/2`).
- `s_eq` itself as an exact characterisation, not an assumption:
  `seq_iff_gap` - `SEqCondition` iff
  `S − (∑ beta_i x_i) * profit = ((∑ beta_i x_i) − 1) * (1−delta) * K`,
  one scalar gap equation in derived quantities; and
  `seq_homogeneous_iff` in primitives under homogeneous beta.

**Lost**

- The scalar equation as a derived conclusion. At the witness the
  restated target holds while `s_eq` fails and canonical
  `DateEquilibrium` fails (`legacy_not_restated`). The restated target
  is strictly weaker; the gap is exhibited, not hidden.
- Any claim that the derived economy selects states satisfying the
  legacy saving condition, or general Strong existence.

**Invented**

- Nothing, provided the qualifier travels: calling the restated target
  "Strong" without "restated", or citing Stage 1811 as closing the
  legacy target, invents the dropped equation. Fitting a parameter to
  force `s_eq` at the witness would invent a derivation; Stage 1811
  explicitly declines it.

**Theorem needed to upgrade**

A derivation of the gap equation from the economy: a fixed-point /
selection theorem showing primitives and a path exist (or that every
path of a stated class satisfies) `seq_iff_gap`'s equation jointly with
the restated legs - same primitives, state and successor, not a
separate tuple - with witness and NEGATIVE (dropping the selection
hypothesis, the witness above already shows failure). Short of that,
the honest upgrade path is hypothesis-explicit: restated target +
named gap hypothesis ⇒ legacy condition, which `seq_iff_gap` already
provides; the hypothesis must be labelled supplied/PARTIAL wherever
used.

**Label / disposition**

- Stage labels: PARTIAL (1807, 1811), counts unchanged.
- §11: restated ⇒ legacy **false** (counterexample witness). `s_eq`
  **preserved under added hypothesis** (the exact gap equation).
  Derivation of `s_eq` from primitives/path **open**.

---

## T-006 - ESC valuation: book stock vs successor base (Stages 1804/1807)

- **Source version**: canonical ESC book stock - Stage 1804 bridge
  `escAssets = escLiabilities = K + Kc`.
- **Target version**: Option-1 successor base - Stage 1807
  `escBase = legacyValue + retained` (depreciated legacy value plus
  retained earnings), `escPost = escBase + aggregateSaving`, the
  denominator of the successor share rule. Stage 1807 audit repair
  identifies `escBase` with Stage 1805 `legacyBase`
  (`escBase_eq_legacyBase`); that identification is between two
  successor-base definitions, not with the book stock.

**Preserved**

- Stock-flow accounting in target terms: successor capital
  `K + Kc = escPost` (`esc_stock_flow`), and successor claim
  accounting cleared of its denominator (`successor_claim_accounting`,
  under `escPost ≠ 0`).
- The exact bridge condition: `esc_iff` (Stage 1804) - book stock
  equals successor base iff `EscLegacyCondition`:
  `delta * K + deltaC * Kc = retained` (depreciation of the book stock
  equals retained earnings).

**Lost**

- Equality of the two valuations in general: witness book assets `2`
  versus `escBase = 7/4` (`legacy_not_restated`); with two holders the
  two bases give different successor shares, so canonical
  `SuccessorEquilibrium` fails (`legacy_base_NEGATIVE`). Timing is the
  content: book stock is pre-depreciation, pre-retained-earnings;
  successor base is post-depreciation plus retained. Identifying them
  loses exactly the depreciation/retained wedge.
- Any market/revaluation semantics: neither side prices the stock;
  `escBase` is an accounting base for share issuance, not a valuation
  theorem about what claims are worth.

**Invented**

- Reading `escAssets = K + Kc` as the incumbent claim base for
  issuance, or `escBase` as a book/market value of ESC assets. Either
  direction invents a valuation identity the NEGATIVE refutes.

**Theorem needed to upgrade**

One of: (a) a valuation-bridge theorem with an explicit revaluation
term - define `V` with `escBase = escAssets + V`, prove `V`'s formula
in derived quantities (depreciation/retained wedge), and prove
successor shares under the two bases differ by a stated, accounted
amount (or coincide under named hypotheses); or (b) a restricted-domain
theorem deriving `EscLegacyCondition` from stated dynamics - noting it
is false at the current witness, so the domain must genuinely exclude
such states, with the exclusion labelled. An economic valuation claim
additionally needs a pricing theorem, which neither version contains.

**Label / disposition**

- Stage labels: PARTIAL (1804, 1807), counts unchanged.
- §11: universal identification **false** (counterexamples above);
  equality **preserved under added hypothesis**
  `EscLegacyCondition`; valuation bridge **open**.

---

## Cross-entry rules this ledger establishes

1. **Conjunction is not composition** (T-001, and §7.6): legs about
   different tuples in one headline must carry the juxtaposition label
   in every downstream citation, or the citation invents integration.
2. **Fixed values are loss, named** (T-002): every parameter fixed to
   `0`/`1` to make a bridge typecheck is listed in the entry; theorems
   depending on the unfixed parameter do not transfer.
3. **Aggregate identities do not identify distribution** (T-002):
   where a balance depends only on an aggregate, the concentration
   NEGATIVE is required evidence, per §6.
4. **Declared ≠ operational** (T-003 template): invariance NEGATIVE,
   disclosure, name-collision check, connect/rename/remove disposition.
5. **Same name, new meaning = semantic revision** (T-001 `alpha`/`wage`,
   T-003 `floorRule`, T-004 `kappaS`): old name, new meaning and
   downstream re-audit listed together (§7.2).
6. **Restatement weakening is recorded, not smoothed** (T-005, T-006):
   dropped equations and failed identifications stay in the ledger as
   exact iff characterisations plus counterexample witnesses; upgrading
   requires the named derivation, never parameter fitting.
7. **Dispositions are per theorem** (§11.3): "the stage is PARTIAL" is
   necessary but not sufficient; each affected theorem is preserved /
   preserved-under-hypotheses / false / open, as recorded above.

## Open items and next actions (no action taken here)

- Workstream 1 registry: replace ledger-local version names with
  registry entries; seed debt register should include at least
  `alpha` (exponent vs profit share), `wage`/`wageC`, `floorRule`
  (two fields), `kappaS` split objects, `escAssets` vs `escBase`,
  fiscal parameter fixings.
- Workstream 2 semantic-spec pilot on 1810–1812 should cite T-001/T-002/
  T-003 in its Translation fields rather than restating them.
- Decision gate (branch 1785–1812 merge question) remains Shehzad's;
  this ledger is evidence for it, not a recommendation to merge or
  publish. No new stages, 1813/1814 frozen, counts 0/2/10 unchanged.
