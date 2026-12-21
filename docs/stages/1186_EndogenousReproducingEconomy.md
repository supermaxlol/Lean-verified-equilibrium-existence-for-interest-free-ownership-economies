# Stage 1186: EndogenousReproducingEconomy (capstone)

**Label: PARTIAL** as a model (Cobb-Douglas, deterministic, conditional
parameter region, unit-labour normalisation, supplied consistency rows
below), scored against the acceptance table below, where several rows are
supplied. The headline takes the no-borrowing wealth and wedge vectors
and the complementary-slackness condition as inputs and returns them
by `rfl`. Only the aggregates are derived. It is not a complete
endogenous reproducing economy: labour aggregate, claim price and the
ownership distribution are supplied.

## What is proved

Assembly only; no new analysis. `ReproducingEconomy` wraps Stage
1184's `Wave4Eq` (joint clearing, both replacements funded from saving
plus retained cash, partial-depreciation Euler equation, portfolio
return equalisation, chosen hours aggregating to unit labour, simplex
shares with aggregate patience, CRRA-optimal compute spending, zero
replacement shortfall) together with no-borrowing KKT data (wealth,
wedge, complementary slackness).

- `endogenous_reproduction` (headline): in the Stage 1184 region
  (`α + γ < 1`, `β, δ, δc ∈ (0, 1)`, `δ * kappa < 1 - γ`, funding and
  price consistency), a reproducing economy exists at the closed-form
  stationary state, with reproduction identities and an interior
  portfolio optimum (Stages 1184, 1182).
- `acceptance_tests`: stationary acceptance rows as properties of any
  such economy (see table).
- `dynamic_leg`: dated Euler, portfolio optimality exactly at return
  equalisation, funding identity with no external term (Stage 1185
  `dynamic_consistency`).
- `convergence_leg`: goods capital to Stage 1131's `Ks`, compute
  capital to investment over outflow, ownership concentrating on a
  unique most patient type (Stage 1185 `convergence`). Binding these
  limits to the Stage 1184 tuple is deferred, as Stage 1185 states.
- `worked_example_wave4`: explicit parameters, compiler-checked (below).
- `welfare`: intratemporal CRRA optimality of the compute bundle and
  wedge accounting (positive wedge forces zero wealth). Intertemporal
  welfare against the stationary state is not claimed.
- `boundaries`: NEGATIVE bundle by citation: 1177 fixed share, 1178
  log not generic, 1179 fixed labour, 1180 ownership not insurance,
  1181 no interior stationary distribution, 1182 supplied allocation,
  1184 stationary not free, 1185 clearing not stability, 1146 owners
  not pinned. The 1183 boundary is `no_borrowing_boundary`, by
  citation of Stage 1183.
- `regressions`: full depreciation / log / `γ = 0` predecessor forms
  (1184); `γ = 0` recovers Stage 1131 capital, `C = 0` with `γ > 0`
  does not recover the two-factor economy (1176).
- `witness_endogenous_reproduction`: headline applied by name at the
  worked-example parameters, tuple `K = 8`, `C = 4`, `Kc = 4`.
- `endogenous_reproduction_NEGATIVE_dropping_hx` (NEGATIVE): shares
  summing to `2` admit no `ReproducingEconomy`; only `hx` dropped.

## Acceptance-test scoring

| Requirement | Status | Discharged by |
|---|---|---|
| Closed production, resource cost deducted once | proved | 1171 identity via 1174 clearing; `acceptance_tests` |
| Capital reproduction, both stocks, partial δ | proved | 1184 `reproduction_exact_wave4`; zero shortfall (1150) |
| Endogenous households: saving | proved | 1177 Euler/policy, in `Wave4Eq.euler` |
| Endogenous households: compute demand | proved | 1178 CRRA optimality, `Wave4Eq.crra` |
| Endogenous households: labour | PARTIAL: hours chosen in 1179, but the aggregate `L = 1` is supplied | 1179 chosen hours; hours aggregating to `L = 1` supplied to 1184 |
| Endogenous households: portfolio allocation | PARTIAL: proved at predecessor level only | 1182 return equalisation + interior optimum; the headline returns `wealth` and `wedge` as supplied (by `rfl`), so no portfolio is derived inside the tuple |
| Endogenous households: worker saving feedback | proved (dated), not bound into stationary tuple | 1180 `saving_feedback`, `worker_policy` |
| No-borrowing KKT in equilibrium | **supplied binding, boundary cited** | wealth/wedge/complementary-slackness fields; single-agent KKT is 1180, equilibrium coexistence is Stage 1183 `kkt_of_supplied_clearing` (integrated), NEGATIVE leg cited as `no_borrowing_boundary`; binding 1183's plans to the stationary tuple remains supplied |
| Endogenous firms: compute input demand | proved | 1169 firm-optimal demand in clearing |
| Endogenous firms: dispatch/clearing of operators | proved at predecessor level, not re-joined | 1154/1155 stand separately; not fields of `Wave4Eq` |
| Ownership issuance/retained/distributions/claims | proved at predecessor level; distribution supplied | 1126/1144/1181/1182; shares, patience types and aggregate patience supplied to 1184 |
| Financing from actual saving + retained, no debt, no external inflow | proved | 1173 funding identity in 1184; `acceptance_tests` |
| Joint clearing goods/labour/compute | proved | 1174 `JointClearing` field; spending = Euler share derived |
| Positive stationary reproduction path | proved | 1184 `stationary_exists`, aggregates unique |
| Dynamic consistency | proved for integrated margins | 1185 via `dynamic_leg`; borrowing wedge cited in `no_borrowing_boundary`, binding to dated leg supplied |
| Convergence to stationary state | **partially proved / binding deferred** | 1185 leg limits via `convergence_leg`; identification of limits with the 1184 tuple not proved |
| Worked example, explicit parameters | proved | `worked_example_wave4` |
| Verification: joint compile, axiom audit, fresh full build, manifest | release gate | not a theorem; run at freeze |

## Worked example

Extends Stage 1176's base (`A = 4, α = 1/2, γ = 1/4, β = 2/3,
uc = 1`) with `δ = δc = 1/2`, `lam = 1/2`, `ph = p = 1`, CRRA
`σ = 2`, `θ = 1/4`, and two household types of unequal patience
(`1/2`, `5/6`) holding equal shares, so aggregate patience is `2/3`;
the impatient type is constrained (`wealth = 0`, `wedge = 1/4`), the
patient type interior (`wealth = 1`, `wedge = 0`). Chosen hours are
`1/2` each at wage `4`, aggregating to unit labour. Compiler-checked
tuple: `kappa = 1/2`, effective patience `4/3`, `K = 8`, `C = 4`,
`Kc = 4`, output `16`, consumption `8`, replacement funding
`saving + retained = 6` (goods replacement `4`, compute replacement
`2`), compute bill `4 = γY`. All identities are verified by unfolding
and `norm_num`/rpow lemmas, in the Stage 1176 pattern.

## Supplied vs derived

Supplied: parameters; distribution primitives `μ, φ, βi, x, m, ℓ`
with chosen hours aggregating to unit labour and share-weighted
patience `β`; compute-claim price condition `computeReturn δc p ph =
1 / β`; input prices with `unitCost q a = uc`; no-borrowing KKT data
`wealth, wedge`. Derived: the economy, stationary tuple, reproduction
identities, acceptance properties, worked-example values, boundaries.

## Design corrections

1. The design sketched `ReproducingEconomy` extending Stage 1176's
   `ProductiveComputeEq`. The integrated Stage 1184 `Wave4Eq` is strictly
   richer (partial depreciation, CRRA, chosen hours, distribution,
   portfolio) and is what the structure wraps.
2. Stage 1183 is integrated (`NoBorrowingComputeEquilibrium`:
   `kkt_of_supplied_clearing`, `constraint_wedge`,
   `unconstrained_euler_false`) and is imported here;
   `no_borrowing_boundary` cites its NEGATIVE leg. The remaining
   supplied step is binding Stage 1183's equilibrium plans to this
   stage's stationary tuple, so the `wealth`/`wedge` fields stay
   named hypotheses. Stage 1180's `worker_policy` provides
   single-agent KKT optimality.
3. Stage 1185's convergence limits are the inherited legs' own limits,
   with binding to the Stage 1184 tuple explicitly deferred there.
   The capstone therefore does not claim convergence to the stationary
   tuple; that identification is an open binding step, scored above.
4. Welfare is stated at integrated strength (intratemporal optimality +
   wedge accounting), not transition-versus-stationary utility
   comparison, which binds with Stage 1183's plans.

## Not claimed

Stochastic risk (Wave 5), incomplete markets (Wave 6),
subscription-market clearing (Wave 7: funding identity plus portfolio
allocation is the Stage 1186 standard), ESC settlement generality
(Wave 8; B1–B3 compute instance stands separately), governance
dynamics (Wave 9), general existence (Stage 1244), endogenous growth
(Stage 1022: endogenous reproduction is the claim, not growth).
Non-unique ownership split is acceptable and proved (1146 boundary).

## Imports

`StationaryPartialDepreciationComputeGE` (1184, bringing 1177–1179,
1181, 1182), `ComputeTransitionStability` (1185),
`ProductiveComputeEquilibrium` (1176, bringing 1146),
`WorkerSavingPartialDepreciation` (1180). Named arguments supplied
explicitly on section-implicit citations throughout. Manifest, lakefile
and axiom-log entries follow CI confirmation; freeze as release after
joint compile, axiom audit and fresh full build.

Witness status: `worked_example_wave4` is a concrete example at
explicit parameters, but it applies Stage 1184's `stationary_exists`
directly, not the headline. Backfill therefore adds
`witness_endogenous_reproduction`, which applies
`endogenous_reproduction` by name at the same explicit parameters
(tuple `K = 8`, `C = 4`, `Kc = 4`), and
`endogenous_reproduction_NEGATIVE_dropping_hx`, which drops only the
named hypothesis `hx : VotedOwnership.Simplex x` (shares
`x = fun _ => 1` over `Bool`, patience `βi = fun _ => 1 / 3` so
aggregate patience is still `2 / 3`); no `ReproducingEconomy` exists
at those shares. Declaration count is now 11 theorems, each with
`#print axioms`. Label PARTIAL matches the formal header. Backfill
additions were not compiled in this round and no CI verdict for them
is in evidence; qualified `#print axioms` lines are present, but
their audit output is not in evidence.

## Batch F hollow audit

PARTIAL assembly. Wealth and wedge are supplied KKT data, returned by equality, not derived from Stage 1183 plans at these prices. Distribution, hours and price consistency are supplied. Worked example is at concrete parameters but applies Stage 1184's
`stationary_exists`, not the headline; `witness_endogenous_reproduction`
now applies the headline by name at the same parameters. Equal unequal-patience shares in that example are a supplied one-date tuple, not an invariant distribution.
