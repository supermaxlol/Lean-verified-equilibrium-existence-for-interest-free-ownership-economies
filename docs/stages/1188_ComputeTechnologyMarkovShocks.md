# Stage 1188: ComputeTechnologyMarkovShocks

**Label: PARTIAL** (per design). Wave 5 supply leg: technology shocks to
compute supply. Finite states only; every claim tagged pathwise, in
expectation, or stationary-law; no almost-sure claim anywhere. Stage 1187
(demand process) and this stage are independent; 1189 joins them.

## What is proved

`TechShock S` bundles the supplied objects: kernel `P` with
`StochasticEconomy.Stochastic P`, productivity `A s > 0`, and the Stage
1147 wear / retirement / obsolescence split `δw s, δr s, δo s` by state
with total rate below one. Derived definitions: `δcS tech s` (total
outflow rate in state `s`), `requiredS tech Kc s = δcS tech s * Kc`,
`kcPath tech h I Kc0` (capital along a history), `meanUnder μ f`,
`scrapMass μ c u`. Twelve theorems, each with `#print axioms`
(including the backfill witness/NEGATIVE pair below). Label PARTIAL
matches the formal header.

- `transition_statewise` (pathwise): `Kc (n+1) = (1 - δcS tech (h n)) *
  Kc n + I n` on every history, outflow splits into worn / retired /
  obsoleted units (Stage 1147 stock-flow form), `δcS` at a fixed state
  is Stage 1147's `δc` at constant rate paths, positivity preserved.
- `replacement_state_contingent` (pathwise): holding the stock constant
  at date `n` iff investment equals `requiredS` at the realised state,
  which is Stage 1150 `required` at the dated rates; one constant
  investment number maintains a nonzero stock in at most one depreciation
  state; obsolescence step-up raises the requirement (Stage 1150
  `obsolescence_raises_required`, named arguments).
- `obsolescence_loss_statewise` (statewise, then in expectation): at new
  unit cost `c s` at or below the pre-shock price `u + q * (δh + ρ)`,
  per-unit loss is the capitalised cost gap
  `((u + q * (δh + ρ)) - c s) / (δh + ρ)` (Stage 1138 `capital_loss`),
  shared by ownership shares (Stage 1138 `loss_shared`), strict when the
  gap is strict (`loss_pos`), and one-step expected loss
  (`StochasticEconomy.expect`) is nonnegative.
- `scrap_region` (statewise and stationary-law): `c s < u` states are
  Stage 1138 `negative_running_value_at_zero_scrap` states; complement is `keep_running_iff`;
  stationary scrap mass in `[0, 1]`, positive when a scrap state carries
  positive mass. Law mass, not a frequency.
- `stationary_mean_depreciation` (stationary-law): a stationary law
  exists (Stage 1110 `exists_stationary` from the kernel rows); under it
  mean total outflow is in `[0, 1)` and mean productivity positive;
  two-state closed forms for mean depreciation and mean productivity via
  Stage 1041 `stationary_mean` (weights `q / (p + q)`, `p / (p + q)`).
- `frontier_shifts` (statewise): a unit-cost order flip across two states
  means neither operator is cheapest in both, so fixed dispatch priority
  is optimal in at most the states where the order agrees; per-state
  frontier cost bound (Stage 1153 `frontier_cost`) and capacity-bound
  cheapest operator cannot serve everyone (`cheapest_cannot_serve_all`),
  all with named `a / q / cap` arguments.
- `output_shares_statewise` (statewise): `Y (A s) α γ K L C > 0` and
  factor payments exhaust output with shares `α`, `1 - α - γ`, `γ` in
  every state (Stage 1167 `output_pos`, `factor_shares`). `γ` is the
  compute exponent; no curvature parameter appears in this stage, so
  there is no 1111-style `γ` collision to rename.
- `mean_depreciation_insufficient` (NEGATIVE, pathwise): investment at
  the stationary mean outflow rate on a history staying in an above-mean
  state leaves shortfall `(δcS tech s - mean) * Kc n > 0` every date
  (Stage 1150 `shortfall`), the stock stays positive and strictly
  declines every date, and cumulative accounting (Stage 1150
  `shortfall_accounting`) charges the whole decline to the shortfalls.
  Planning replacement at mean depreciation underfunds exactly in
  persistent bad states.
- `reserve_not_insurance_statewise` (NEGATIVE, statewise): Stage 1138
  `reserve_not_insurance` at each state: a physical reserve maintains
  quantity, not value, in obsolescence states; value loss strictly
  positive below the pre-shock price.
- `degenerate_regression`: constant history recovers the deterministic
  Stage 1147 transition and Stage 1150 requirement at constant rates; a
  constant outflow rate is its own stationary mean under every law. The
  stochastic layer contains the deterministic layer.
- `witness_output_shares_statewise`: `output_shares_statewise` applied
  by name at `α = γ = 1 / 4`, `K = L = C = 1`, two-state shock with
  `A s = 2`, `δw s = 1 / 4`, `δr s = δo s = 1 / 8`.
- `output_shares_statewise_NEGATIVE_dropping_hK` (NEGATIVE): same
  shock and parameters except `K = 0`, dropping only `hK : 0 < K`;
  output is `0`, so the positivity conjunct fails.

## Supplied vs derived

Supplied: kernel and its stochasticity, `A s`, depreciation split by
state, unit costs `c s`, operator input prices by state, shares, prices
`q u δh ρ`, investment path where used. Derived: transition, replacement
requirement by state, loss incidence and expected loss sign, scrap mass
bounds, stationary means, frontier flip consequences, output shares,
shortfall path under the mean-rate rule. Nothing about the shock law is
derived beyond stationary existence and means.

## Design corrections / deviations

1. Design theorem 3 wrote the obsolescence loss as `(c - c') / (δh + ρ)`.
   Stage 1138's `capital_loss` capitalises the gap between the pre-shock
   price `u + q * (δh + ρ)` and the new cost `c'`. The theorem states
   the 1138 form exactly; `(c - c')` is recovered only if `c` denotes
   that pre-shock price.
2. Design theorem 2 cited Stage 1150 `target_preserved_iff`; the integrated
   statement is about a constant target held at all dates. The stage
   proves the dated iff directly and identifies `requiredS` with Stage
   1150 `required` at the dated rates, which is the state-contingent
   content; `trichotomy` is not separately restated.
3. The NEGATIVE is stated as the mean-rate rule underfunding on a
   persistent above-mean history, with exact shortfall and cumulative
   accounting, rather than by constructing two kernels with equal
   stationary means: worst-history shortfall over all histories does not
   distinguish kernels (a bad run is a history under either), so the
   kernel-comparison form would need law-weighted run probabilities,
   which belong to Stage 1192's quantifier separation. The proved form
   is the mechanism that stage will weigh.
4. `TechShock` follows the design structure exactly (no cost field);
   unit costs `c s` and operator prices by state enter as supplied
   theorem parameters, as the design's supplied list allows.
5. `output_shares_statewise` is added to bind `A s` into Stage 1167
   production (the design imports `Y`, `factor_shares` without a numbered
   theorem); theorem count was ten, inside the design's 9–11, before
   the backfill witness/NEGATIVE pair brought it to twelve.

## Not claimed

Equilibrium price process or dispatch under shocks (1191), stochastic
general equilibrium (1193), priced obsolescence risk before arrival,
stationary-law uniqueness or convergence without supplied ergodicity,
almost-sure frequencies or ruin, reserves or dividends as insurance
against value loss, any number about real hardware or a real economy.
Label PARTIAL: infrastructure for 1189–1193, not a closed economy.

## Verification status

Backfill additions (`witness_output_shares_statewise`,
`output_shares_statewise_NEGATIVE_dropping_hK`) were not compiled in
this round and no CI verdict for them is in evidence; qualified
`#print axioms` lines are present, but their audit output is not in
evidence. Integrated only, not compiled; no local build run. Citations verified by
reading the integrated modules: `StochasticEconomy.Stochastic/expect`
(1040), `MarkovShocks.mean/stationary_mean` (1041),
`MarkovStationary.Law/exists_stationary` (1110, conclusion uses
`InvariantLaws.Stationary`), `ComputeCapitalTransition.δc` (1147),
`ComputeReplacementPolicy.required/shortfall/obsolescence_raises_required/
shortfall_accounting` (1150, section-implicit `Kc I δw δr δo` supplied by
name), `HardwareObsolescenceShocks.V/capital_loss/loss_pos/loss_shared/
negative_running_value_at_zero_scrap/keep_running_iff/reserve_not_insurance` (1138, section-implicit
`q u δh ρ` supplied by name where they occur; `keep_running_iff` takes
only `u`), `HeterogeneousComputeOperators.unitCostOp/FeasibleOp/
frontier_cost/cheapest_cannot_serve_all` (1153, section-implicit
`a q cap` supplied by name), `ComputeAugmentedProduction.Y/rentC/wageC/
rC/output_pos/factor_shares` (1167, explicit arguments).
`CapacityReplacement.K` in `reserve_not_insurance_statewise` is named
through the transitive import via Stage 1138/1150, as in other integrated
stages. Manifest, lakefile and axiom-log entries follow CI confirmation.
