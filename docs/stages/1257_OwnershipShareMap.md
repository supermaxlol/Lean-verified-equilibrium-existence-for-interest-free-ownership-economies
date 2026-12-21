# Stage 1257 — OwnershipShareMap

**Label: PARTIAL.** 26 declarations, `#print axioms` on each.
Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest,
lakefile and axiom-log entries follow CI confirmation.

## Objective

Milestone 2 (who owns what) opens by stating the one share
successor the joined Wave A economy runs, derived from household
choices plus the saving, issuance, payout and transfer rules.
Three successor equations coexisted — Stage 1237 `StepWith` at
supplied `par.κ` with an uncapped vote, Stage 1253 `lamUsed` at
capped weights with bare `issue`, Stage 1254 preservation for
`StepWith` only — the issuance rate `γi` was derived nowhere in
Stages 1248–1255, and `par.κ` was disconnected from derived
saving. No new dynamics is defined: the successor is Stage 909
`stepK` at named arguments, and the regressions are theorems.

## Definitions

- `weightsOf par i = par.βi i` (log case, derived below).
- `weightsCRRA par i = (par.βi i) ^ (1 / par.σ)` (CRRA case).
- `gammaIOf ph funds alloc Kc = invCOf ph funds alloc / Kc`:
  Stage 1251 residual compute investment per unit compute
  stock. As landed, Stage 1255 `ctxOf` carries funds and
  allocation but no issuance-rate field, so the numerator is
  stated against Stage 1251 funding fields and read off the
  context in `gammaI_ctxOf`.
- `shareSuccessor par c γi x = stepK γi (lamUsed c x)
  (weightsOf par) x`; `shareSuccessorCRRA` at `weightsCRRA`.

## Theorems

1. `lamUsed_mem_Icc` — used rule in `[0, 1]` under governance
   ranges.
2. `weights_derived_log` — at `σ = 1`: Stage 1240 saving best
   response is `{par.βi i}`; optimal carry is that fraction of
   wealth (Stage 882); wealth-share step is
   `saveStep (weightsOf par)` (Stages 882/1122); successor
   identity; Stage 1144 fair-issue financing price leg.
3. `weights_derived_crra` — Stage 1178 saving share factors as
   common return factor times `weightsCRRA`; factor cancels in
   `saveStep` (Stage 1122 `saveStep_smul`); successor identity;
   patience ordering preserved. New join: nothing in the base
   links `savingShare` to `saveStep`.
4. `gammaI_defined` — rate non-negative from Stage 1251
   funding bounds; zero exactly when allocation exhausts
   funds. No positive lower bound claimed.
5. `gammaI_ctxOf` — numerator read off Stage 1255 `ctxOf`.
6. `successor_simplex_floor` — simplex (Stage 985), equal-part
   floor (Stage 882), floor positive iff `γi > 0` and rule not
   full pro rata, positivity then created everywhere.
7. `lamUsed_eq_votedRule`, `lamUsed_agreement` — non-binding
   cap (`1 ≤ voteCap`) at simplex shares makes capped weights
   the shares; agreement with the Stage 1237 vote when
   `c.lo = par.lo`.
8. `regression_stepWith` — under named `par.κ = weightsOf par`
   (Stage 1249's modelling choice, adopted explicitly),
   matching `γi` and vote agreement, successor is the
   `StepWith` successor, so Stage 1254 preservation applies.
9. `vote_cap_changes_rule` (NEGATIVE exhibit) — shares
   `(3/5, 1/5, 1/5)`, cap `1/4`: used rule `1/2` against
   uncapped `1`; issued successors differ. Vote agreement
   cannot be dropped.
10. `regression_bare_issue` — Stage 1253 bare-`issue`
    successor equals share successor iff saving step is the
    identity, characterised pointwise; equal weights
    sufficient (Stage 1127); equal shares alone are not
    sufficient (design sketch corrected); differ exhibited at
    patience `(1/2, 5/6)`, equal shares.
11. `labour_income_breaks_multiplicativity` (NEGATIVE) —
    Stage 1249 income is affine in shares; no positive weights
    make amount-shares `saveStep w x` at all positive simplex
    shares under positive heterogeneous non-share income
    (exhibit `(1, 0)` on `Fin 2`; ratios `3` vs `7 / 3`).
    Amounts and weights are distinct objects.
12. `pro_rata_unfinanceable` (NEGATIVE) — pro-rata purchase at
    the fair price can exceed saving (exhibited); `issue`
    allocation is a rule in that region; Stage 1207
    subscription clearing cited as the financed alternative.
13. `share_map_regressions` — Stage 1181 `share_dynamics`
    step, Stage 1228 `patience_path` step with rule identified
    as `lamUsed` under non-binding cap, Stage 1122
    `kappa_pinned`, Stage 1249 rescaling invariance.
14. `witnessParamsOf`, `witnessConstitution`, `witness_valid`,
    `share_map_witness` — non-vacuity, below.

## Non-vacuity witness

`Fin 2` types, masses `(1/2, 1/2)`, patience and saving weights
`(1/2, 5/6)` (identification holds), equal shares, constitution
low rule `1/2`, vote cap `1`, issuance rate `1/4` from explicit
funding (`gammaIOf 1 (fundsOf 1 0) (3/4) 1`). Proved:
validity at `σ = 1` and `σ = 2` field by field, simplex,
computed `lamUsed = 1` with vote agreement, successor
`(3/8, 5/8)` (unequal — saving step visibly moves shares),
saving best response at the instance, CRRA weights ordered as
patience with first CRRA weight above the log weight. Every
hypothesis of `weights_derived_log` and of the
`regression_stepWith` conditions holds here.

## Supplied vs derived

Derived: log and CRRA weights, issuance rate and its sign,
successor simplex/floor, three-successor regressions under
named conditions. Supplied: constitution/menu, agenda and
payoff channels (Stage 1253), identity assignment behind the
cap (Stage 1231), per-date prices/returns, successor adequacy
(Stage 1254), and `par.κ = par.βi` where used. Stage 1249
`marginalSavingRate` is deliberately not used as weights (zero
in the binding region).

## Deviations from design sketch

- `InvariantDomainAndTruncation` import dropped: no declaration
  from it is cited; domain preservation enters through the
  `StepWith` regression statement in prose. All other design
  imports used by qualified name, plus
  `DynamicComputeEquilibriumState`, `CRRAComputeHouseholds`,
  `UnequalPatienceComputeGE`, `UnequalPatienceComputeVoting`,
  `GovernedEconomy`, `EndogenousComputeSubscriptions` for the
  regression and NEGATIVE legs.
- Equal shares are not sufficient for bare-issue equality
  (saveStep at equal shares is `w i / ∑ w`); characterisation
  stated instead.
- 23 declarations against the sketch's 10–12: witness
  parameters/validity and the two rule lemmas are separate
  declarations, each axiom-printed.

## Limits

PARTIAL, identification/assembly. No fourth dynamics; limits
are Stages 1258/1259; governance inside the loop is Milestone
3; no positive lower bound on `γi`; pro-rata financeability
and amount multiplicativity refuted, not assumed.

## Stricter audit fix

`weights_derived_log_witness` keeps every leg. `successor_simplex_floor_witness` has used rule one half and floor one thirtieth. Status remains PARTIAL.

## Backfill check (1255-1259 round)

Witness already present (`weights_derived_log_witness` applies
`weights_derived_log` by name, `successor_simplex_floor_witness`
applies `successor_simplex_floor` by name); the same-model
NEGATIVE was missing and is added:
`hsigma_necessary_same_witness` drops the single named
hypothesis `hσ : par.σ = 1` at the witness model with
curvature `2` (validity, return `2`, wealth `(1, 1)`, issuance
`1 / 4` all hold) and the saving-best-response leg fails at
type `1`, where the share is `(5 / 12) ^ (1 / 2)`, not `5 / 6`.
Qualified `#print axioms` added. Label remains PARTIAL.
