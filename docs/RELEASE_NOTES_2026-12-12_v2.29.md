# Release notes: 12 December 2026 (v2.29)

Extends v2.28 (826 modules, 5,519 audited declarations) with Stages 984–1039 (58 modules, 934 audited
declarations). No earlier module is changed. Stages 1020 and 1021 each have a supplement module, so 56
stages give 58 modules.

- Modules: 884 (was 826). Audited declarations: 6,453 (was 5,519).
- The new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Verification.** The CI `lake build` of the whole library on the working branch completes with 0
errors and 0 warnings. Each of the 58 new modules has its axiom log in `evidence/axioms/` and its
source hash, log hash and audited names in `evidence/verification-manifest.json`, and
`scripts/verify_release.py` passes. The date 12 December 2026 is set at publication.

## Why this release

The v2.28 roadmap (Stages 984–1039) asked for seven things. Ownership dynamics with many households.
Optimal capital paths with partial depreciation. Labour chosen along the whole transition. One
integrated economy with households, an enterprise, issuance and prices. The link from finite to
infinite horizons. One end-to-end theorem for that economy. And a set of extensions. This release
does each of these in the senses stated below, and states where each one stops.

Each stage below gives its label as the stage note states it (PROVED, PARTIAL, OPEN, NEGATIVE), or
the note's status line where the note gives no label. The number in brackets is the count of
audited declarations.

## What is new

### Part I. Ownership dynamics with many households (984–994, 11 modules, 84 declarations)

- **984** `ManySaverMap` (7). Status: proved, draft build. The `n`-household share map is a positive
  matrix followed by rescaling, and it keeps total ownership one. Not claimed here: invariance and
  convergence, done in 985–990.
- **985** `ManySaverInvariant` (10). Status: proved, draft build. The simplex is invariant, every
  share is above the equal-issuance floor from date 1, and the map's unique fixed point is the split
  of Stages 967–969. Open: convergence, done in 986–988.
- **986** `ManySaverRatio` (7). Status: proved, draft build. The ratio of largest to smallest share
  relative to the stationary split falls by a factor `ρ < 1` every period, for any number of savers.
- **987** `ManySaverStable` (4). Status: proved, draft build. The stationary split is stable, with a
  geometric bound near it. Open: starts on the boundary of the simplex, done in 988.
- **988** `ManySaverConverge` (6). Status: proved, draft build. With `γ > 0` and `λ < 1`, the share
  path reaches the unique stationary split from every start, at a geometric rate that does not
  depend on the start. Open: saving fractions that change, a household that saves nothing.
- **989** `ManySaverBoundary` (8). Status: proved, draft build. With `γ = 0` or `λ = 1` there is more
  than one stationary split, so one split reached from every start fails.
- **990** `ManySaverRate` (6). Status: proved, draft build. The factor lies between the issuance
  weight `θ` and `θ κ_max / κ_min`, and equals `θ` exactly with equal saving. Open: the exact
  asymptotic rate with unequal saving.
- **991** `ManySaverForget` (8). Status: proved, draft build. With bounded saving fractions that
  change over time, two paths forget their starts at a geometric rate. Open: convergence of each
  path when the fractions do not settle.
- **992** `PatienceConverge` (6). Status: proved, draft build. With the log saving rule `κ = β`, the
  joint path of Stage 885 converges to one split, ordered by patience, with a positive floor. Open:
  the no-borrowing path, utility other than log.
- **993** `TiedSavers` (15). Status: proved, draft build. Tied savers at one saving fraction go to an
  equal split at an exact geometric rate; at `λ = 1` any split among them rests. Open: unequal
  fractions among the tied set, fractions derived from one price path.
- **994** `ReachableSplits` (7). Status: proved, draft build. Possible, one-step reachable and resting
  splits are the same set; with fixed positive fractions exactly one split is reached. Open: which
  split is best by any welfare criterion.

### Part II. Ramsey with partial depreciation (995–1002, 8 modules, 105 declarations)

- **995** `RamseyFinite` (6). No label stated; status: drafted, awaiting compile. An optimal
  finite-horizon plan exists for continuous utility, and leaves no terminal capital. Open: log utility.
- **996** `RamseyBounded` (7). No label stated; status: drafted, awaiting compile. Capital stays
  bounded, and an optimal infinite plan exists for bounded continuous utility. Open: unbounded
  utility such as log or CRRA.
- **997** `RamseyEuler` (4). No label stated; status: drafted, awaiting compile. The Euler equation is
  necessary at an interior date of a finite-horizon optimum. Open: corners and the last date.
- **998** `RamseyUnique` (6). No label stated; status: drafted, awaiting compile. The finite-horizon
  optimum is unique for strictly concave utility. Open: the infinite-horizon problem.
- **999** `RamseyConverge` (24). **PARTIAL.** Any monotone policy with the stated sign conditions
  converges from either side; the only interior limit of an Euler path is `K*_δ` for every `δ`. The
  optimal policy has these properties only for `δ = 1` and log utility. Open: the optimal policy for
  `δ < 1`.
- **1000** `RamseySpeed` (23). Speed **PROVED** exactly and globally for `δ = 1`; the rate for
  `δ < 1` is **OPEN**. `K*_δ` rises with `A` and `β` and falls with `δ`; in `α` it rises only under a
  condition (NEGATIVE without it). The linearised stable root lies in `(0, 1)` for every `δ`.
- **1001** `RamseyLimits` (18). **PROVED** as stated. Limits of `K*_δ` in `δ`, `β` and `A`, including
  divergence without wear; `δ = 1` reproves Stages 945–950. Open: limits of the optimal path itself.
- **1002** `RamseyDecentral` (17). **PROVED** for one representative household. A planner path with
  Euler and transversality is a competitive equilibrium of the ownership economy, and conversely; the
  Euler equation is the ownership return of Stage 358. Open: several saving households; for `δ < 1`
  the results are conditional on such a path existing.

### Part III. Labour chosen along the transition (1003–1009, 7 modules, 100 declarations)

- **1003** `LabourAllTypes` (7). No label stated; status: drafted, awaiting compile. One closed form
  for hours, interior and corner, for every household type.
- **1004** `LabourAggregate` (7). No label stated; status: drafted, awaiting compile. Aggregate labour
  supply is continuous and never falls with the wage.
- **1005** `FactorPrices` (8). No label stated; status: drafted, awaiting compile. Wage and rent away
  from the stationary state are the marginal products, exhaust output and depend only on `K / L`.
- **1006** `LabourEquilibrium` (5). No label stated; status: drafted, awaiting compile. For given
  capital, exactly one positive labour level clears the market when one type lives on wages alone.
  Open: existence when every type has non-labour income.
- **1007** `LabourCorners` (22). **PROVED** with given incomes. Who works at the clearing wage, and how
  labour, the wage and `K / L` move with capital. Open: incomes that move with `K` or `L`.
- **1008** `LabourTransition` (27). **PROVED** for a constant saving share with incomes fixed along the
  path. The joint map for `(K_t, L_t)` is well defined, positive and bounded.
- **1009** `LabourConverge` (24). **PARTIAL.** Capital and labour converge from every start; the joint
  stationary state of Stages 974–978 is the limit exactly when `s = s*`, and the corner of Stage 978 is
  solved. Failures at `δ = 0`, `s = 0` and `s ≠ s*` are proved. Open: holder income moving with the
  path, optimal saving.

### Part IV. The integrated economy (1010–1017, 8 modules, 152 declarations)

- **1010** `HouseholdState` (18). **PROVED** (definitions and bridge lemmas). One state record under the
  share map, resources, prices, incomes and hours. Open: no dynamics claimed.
- **1011** `HouseholdPlan` (21). **PARTIAL.** Sufficiency for the joint hours and saving problem, with
  and without no borrowing; necessity of the saving Euler condition at finite horizons. Open:
  existence at general prices, infinite-horizon necessity.
- **1012** `EnterpriseInvest` (25). **PROVED** for the claims stated. Profit maximisation with zero
  profit; investment financed by selling units at value, with no loan and no transfer. Open: bids as
  optimal saving.
- **1013** `IntegratedIssuance` (17). **PROVED** for the claims stated. Financing with `λ = 1` gives the
  many-saver map with no transfer; the equal grant (`λ < 1`) is a value transfer; `δ = 1` breaks
  financing.
- **1014** `IntegratedFinite` (19). **PARTIAL.** A finite-horizon equilibrium exists and is unique, by
  forward recursion. Open: optimal saving, dividend income in the hours decision.
- **1015** `IntegratedStationary` (15). **PROVED** for the claims stated. The stationary equilibrium
  exists and is unique, with issuance rate `δ / (1 - δ)`; at `s = s*` it is the patient Ramsey state.
- **1016** `IntegratedStability` (17). **PARTIAL.** Global convergence of the whole path is **PROVED**
  for constant `s`, given `κ_i > 0`, `λ < 1`, `0 < δ < 1` and given `m_i`, including a moving issuance
  rate; the failure cases are **PROVED** (NEGATIVE). Optimal saving or dividend income is **OPEN**.
- **1017** `IntegratedWelfare` (20). **PARTIAL.** Shares and dividends are ordered by saving, with a
  floor and a ceiling; welfare holds only for the representative household at `s = s*`. Open: Pareto
  efficiency of the many-household equilibrium.

### Part V. From finite to infinite horizon (1018–1023, 8 modules, 168 declarations)

- **1018** `DerivedOutput` (24). **PROVED** for the claims stated. Enterprise capacity in Stage 874 is
  derived from technology and equilibrium labour, which discharges its capacity and survival
  hypotheses. Open: the capital path is given or taken from Stage 1014, not produced inside 874.
- **1019** `ReproductionBridge` (26). **PARTIAL.** The stationary state is a Stage 876 reproduction
  exactly when `s < 1`, with the ownership return equal to the net rent. Open: that the Stage 874
  equilibrium is the reproduction path.
- **1020** `HorizonLimit` (18). **PROVED** (constant `s`, given `κ_i` and `m_i`; the `t → ∞` limits
  need `λ < 1`). Horizon-`T` equilibria converge in the product topology to the infinite-horizon
  equilibrium; convergence is not uniform in `t`.
- **1020 supplement** `HorizonOptimal` (22). **PROVED** for bounded continuous utility. Berge's
  maximum theorem, the Bellman contraction, the value function and finite-horizon values converging
  to it at rate `β^T`. Open: log utility.
- **1021** `InfiniteEquilibrium` (10). **PARTIAL.** The infinite-horizon equilibrium with endogenous
  labour exists, is unique and converges, for constant `s` and given `κ_i` and `m_i`. Saving that
  solves the households' problems is **OPEN**.
- **1021 supplement** `InfiniteOptimal` (24). **PROVED** for bounded continuous utility; **PARTIAL**
  relative to the Stage 1021 goal. Principle of optimality, a unique continuous optimal policy and a
  unique optimum. Open: log utility, and the policy inside the integrated equilibrium.
- **1022** `BalancedGrowthPath` (28). **PARTIAL.** Balanced growth with exogenous technical change
  exists, is unique and attracts every path. Endogenous growth is **OPEN**, and **NEGATIVE** for this
  technology: the long-run rate is `g` whatever `s`, `κ` or `λ`.
- **1023** `InfiniteBoundary` (16). **PROVED** (NEGATIVE results at each boundary). `δ = 0`, `δ = 1`,
  `λ = 1`, `s ≠ s*`, `s = 0` and `δ + g ≤ 0` each break a stated part of the result.

The supplements `HorizonOptimal` (1020) and `InfiniteOptimal` (1021) adapt parts of LeanEconomics
(https://github.com/LeanEconomics/LeanEconomics, Apache License 2.0): Berge's maximum theorem,
hemicontinuity of intervals, and the shape of the Bellman operator and its contraction and
concavity arguments. Nothing is imported from that library. The adapted proofs are restated and
credited in those two files.

### Part VI. The final integrated economy (1024–1028, 5 modules, 92 declarations)

- **1024** `ProductiveOwnershipEconomy` (22). **PROVED** (definitions and projections). One object
  bundles the primitives and standing hypotheses, and projects them to every earlier module.
- **1025** `MainExistence` (9). **PARTIAL.** Existence and uniqueness, one stationary equilibrium,
  global convergence, derived output, the share floor and balanced growth, collected for one
  economy. Open: saving share and fractions from household problems, dividend income in hours.
- **1026** `DecentralWelfare` (18). **PARTIAL.** Every statement is **PROVED**; welfare holds only in
  the representative economy at `s = s*`, distribution only at the stationary equilibrium. Open:
  any welfare theorem with several saving households.
- **1027** `DomainAtlas` (32). **PROVED** for the claims stated; the boundary results are
  **NEGATIVE**. On the domain `Valid` and `λ < 1`: uniqueness, stability and signed comparative
  statics in `s`, `A` and `δ`; the capital share `α` is not signed.
- **1028** `EndToEnd` (11). **PARTIAL.** `productive_ownership` joins ten components for a valid
  economy with `λ < 1`. Every component is **PROVED**. The partial points are the given saving
  share, fractions and incomes. Core scope is frozen here.

### Part VII. Extensions (1029–1039, 11 modules, 233 declarations)

- **1029** `RepeatedContribution` (27). **PROVED** for the claims stated. Contributions chosen cycle by
  cycle: free riding is the same in every cycle, and shares tend to `1/n` for `λ > 0`.
  Forward-looking contributions are **OPEN**.
- **1030** `SecondaryTrading` (19). **PROVED** for the claims stated. The secondary market clears only
  at value; after an issue at the no-arbitrage price, trade at it is neutral. Open: trade from risk
  sharing or different beliefs.
- **1031** `StrategicIssuance` (16). **PROVED** for the claims stated, with two **NEGATIVE** results.
  The fair price is the only transfer-free price; captive buyers give no best price; with an equal
  grant no price is transfer-free. Open: a full game with strategic buyers.
- **1032** `FundingProvider` (18). **PROVED** for the claims stated. An interest-free loan breaks even
  only when output covers the principal in every state; between `min y` and `E y` only ownership
  finance funds the project. Open: verification cost of the share contract, repeated lending.
- **1033** `ReserveExit` (14). **PROVED** for the claims stated (the run is **NEGATIVE** below `ρ*`).
  The least reserve that pays claims and exits at net asset value is `ρ* = ē + (1 - ē) ℓ̄`. Open:
  exit bounds from holder choice, gates and fees.
- **1034** `CRRAOverlapSaving` (16). **PROVED** for the claims stated (the portfolio comparison is
  **NEGATIVE** for the log rule beyond log). CRRA saving with overlapping payoffs has a closed form,
  and the saving rate depends on the return for every non-log CRRA utility.
- **1035** `StoneGearyComplements` (22). **PROVED** for the claims stated (the boundary example is
  **NEGATIVE**). Stone-Geary gross complements have exactly one equilibrium when subsistence lies
  inside capacity; the stated boundary example, with subsistence equal to capacity, has two.
- **1036** `ForwardValuation` (20). **PROVED** for the claims stated; the boundary results are
  **NEGATIVE**. For dividends that do not depend on holdings, the forward value is the unique bounded
  fixed point. Open: payouts that depend on holdings (Stage 795).
- **1037** `FiatNoBubble` (14). **NEGATIVE** (proved) for positive value of fiat money without
  frictions; **PARTIAL** for positive value, proved only with a service flow given as a primitive.
- **1038** `NonStationaryEquilibrium` (15). **PROVED** for Classes A and C; **PARTIAL** for Class B.
  Non-stationary equilibria exist for the constant-share economy and for time-varying technology.
  Open: optimal saving with endogenous labour and shares.
- **1039** `BoundaryAtlas` (52). **PROVED** (by import) for every entry; **PARTIAL** relative to a
  complete atlas. Entries B01–B52 index the boundary theorems of Stages 984–1038.

So the many-saver share path now converges from any start, labour is chosen at every date, and one
economy with households, an enterprise, issuance at the unit price and derived output has a unique
equilibrium that converges to a unique stationary state. This is proved for the stated economy: a
constant saving share `s`, given saving fractions `κ_i`, given incomes `m_i` in the hours decision,
and `λ < 1`.

## Not claimed

- That the saving share `s`, the fractions `κ_i` or the incomes `m_i` are the outcome of households'
  own intertemporal problems at equilibrium prices. That fixed point is not built.
- Existence of an optimal plan and of a policy function for log utility when `δ < 1`. Optimal saving
  is proved for a representative household with bounded continuous utility only, and that policy is
  not placed in the integrated economy.
- Dividend income in the hours decision.
- Endogenous growth. For this technology it fails: growth is the given rate `g`.
- That the floor under every share is free. It is paid by the equal grant, which is a value transfer.
  The transfer-free case `λ = 1` loses the floor and the unique split.
- Pareto efficiency, or any welfare ranking, of the many-household equilibrium.
- That the Stage 874 equilibrium is the reproduction path of Stage 876.
- Positive value of fiat money without a friction supplied as a primitive.
