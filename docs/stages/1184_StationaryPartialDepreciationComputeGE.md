# Stage 1184: Stationary partial-depreciation compute GE

**Module:** `formal/StationaryPartialDepreciationComputeGE.lean`
**Status: PARTIAL.** Cobb–Douglas, deterministic, conditional parameter
region, unit-labour normalisation, distribution/hours/claim-price
consistency supplied. General existence remains Stage 1244; transition
and stability are Stage 1185; the reproducing-economy capstone is 1186.

## Objective

Positive stationary equilibrium of the full Wave 4 system: partial
depreciation of both stocks, CRRA households (1178), chosen labour
(1179), unequal-patience ownership distribution (1181), portfolio
allocation (1182), joint clearing (1174 form), assembled at one tuple.

## Construction

Partial depreciation moves the stationary capital–output ratio. The
Euler equation `β (1 − δ + rent) = 1` with rent share `α` pins
`K / Y = kappa := sstar α β δ / δ` (Stage 1177 `stationary_share`), not
Stage 1175's `α β (1 − γ)`. The Stage 1175 closed form at effective
patience `betaEff = kappa / (α (1 − γ))` has exactly `K = kappa · Y`
and bill `uc · C = γ · Y`, so aggregate existence and uniqueness are
Stage 1175's read at `betaEff`. Remaining legs are assembled by
citation: joint clearing with goods investment `δK`, funding of both
replacements (`δK` saving, `ph · δc · Kc` retained), return
equalisation with interior portfolio optimum (1182), CRRA-optimal
spending of the compute bill at derived expenditure `e = uc·C / share`
(1178), chosen hours in `[0,1)` aggregating to one (1179), simplex
shares with `aggPatience βi x = β` (1181), zero compute shortfall
(1175 `compute_reproduction` at outflow split `(δc, 0, 0)`).

## Theorems

1. `stationary_aggregates`: closed form positive, bill paid,
   `K = kappa · Y`, firm-optimal, Euler exact, prices positive.
2. `stationary_exists` (headline): `Wave4Eq` at the closed form, all
   legs simultaneously, plus interior portfolio optimum.
3. `stationary_unique_aggregates`: bill + Euler ratio ⇒ closed form.
4. `distribution_leg`: 1181: interior stationary distribution under
   full sale forces equal patience; issuance floor bounds shares below.
5. `reproduction_exact_wave4`: both bills funded internally,
   `cons + δK + uc·C = Y` (resource cost once), factor incomes
   `(1 − γ)Y`, zero shortfall, zero external inflow.
6. `regressions`: `δ = 1`: `kappa = αβ`, `betaEff = β/(1 − γ)`;
   `σ = 1`: share `= θ`; `γ = 0`: two-factor output.
7. `parameter_region_boundary`: `α + γ ≥ 1` kills the wage;
   `δ·kappa ≥ 1 − γ` leaves no positive consumption; Euler only at
   ratio `kappa`.
8. `stationary_not_free_wave4` (NEGATIVE): funds below the two
   replacement bills ⇒ no internal funding identity at those funds.

9. `shares_above_one_no_positive_wage_NEGATIVE` (NEGATIVE): dropping
   `α + γ < 1` kills the positive-wage leg at the closed-form stocks.
   Every other parameter hypothesis is retained.

10. `stationary_exists_witness`: headline applied by name at explicit
    parameters (`A = uc = ph = 1`, `α = γ = 1 / 4`,
    `β = δ = δc = lam = 1 / 2`, `p = 3 / 2`, `σ = 2`, `θ = 1 / 2`, one
    type), with distribution, hours, labour-aggregate, input-price and
    claim-price consistency as named supplied hypotheses. This
    conditional application does not close joint inhabitation, which
    remains OPEN.
11. `stationary_exists_NEGATIVE_dropping_hprice` (NEGATIVE): same
    parameters and supplied consistency with `p = 0`; only `hprice`
    fails, and the portfolio and Euler legs contradict each other, so
    the headline conclusion fails.

## Supplied vs derived

Supplied: parameters; distribution primitives `μ, φ, βi, x, m, ℓ` with
hours aggregating to `L = 1` and share-weighted patience `β`; claim
price condition `computeReturn δc p ph = 1/β`; `unitCost q a = uc`.
Derived: full tuple `(K, Kc, C, w, r, cons, savings, retained)` and all
legs. Stages 1180/1183 were integrated but not imported here; binding is OPEN at integrateding time, so worker
saving feedback and borrowing-constraint wedges enter only through the
supplied consistency hypotheses: deferred, flagged in the module, not
claimed.

## Design corrections

- Design regression "`δ = 1` recovers 1175/1176" is not exact at the
  same `β`: 1175 saves `αβ` out of net output `(1 − γ)Y`; the Euler
  ratio is against gross output. Recovered form is 1175 at effective
  patience `β/(1 − γ)`, proved in `regressions`.
- `γ = 0` regression is stated as two-factor output recovery
  (`recovers_factor_prices`), the input to A1's `resources` identity,
  rather than the full A1 tuple (which needs the A1 distribution
  construction, not just aggregates).
- Distribution uniqueness is not claimed from aggregates: 1181 shows
  the issuance rule, not the aggregate state, pins the distribution.

## Imports

`StationaryProductiveComputePath` (1175), `PartialDepreciationHouseholdSaving`
(1177), `CRRAComputeHouseholds` (1178), `TransitionDividendLabour`
(1179), `UnequalPatienceComputeGE` (1181),
`HouseholdPortfolioComputeEquilibrium` (1182). All citations verified by
grep; section-implicit arguments supplied by name. No sorry/admit;
`#print axioms` per theorem. Manifest/lakefile/axiom-log entries follow
CI confirmation.

## Batch F hollow audit

PARTIAL stationary assembly. Distribution, hours and claim-price consistency are supplied. Aggregates are closed form in the parameter region. General existence and transition binding are OPEN here. Exact construction: savings is the goods replacement bill and retained is the compute replacement bill. Funding identity is rfl. Hours, labour aggregate, simplex and aggregate patience legs are copied from hypotheses. Budget derivation is OPEN. Joint inhabitation witness is OPEN.

Backfill witness/NEGATIVE added in this pass, not compiled locally; CI is the verdict. Audited `#print axioms` count for this module: 9 → 11. Status remains PARTIAL.
