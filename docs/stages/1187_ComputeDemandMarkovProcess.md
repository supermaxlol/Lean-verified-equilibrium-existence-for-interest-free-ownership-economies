# Stage 1187 — Compute demand as a Markov process

Module: `formal/ComputeDemandMarkovProcess.lean`
Namespace: `ComputeDemandMarkovProcess`
Status: **PARTIAL**

First stage of Wave 5 (stochastic ownership economy, milestone C).
Stages 1169/1172 derived compute demand at one date — households
spend share `θ` of expenditure, firms spend share `γ` of output
value. This stage puts demand under finite-state Markov shocks in
Stage 1040's probability language: supplied kernel `P` with
`StochasticEconomy.Stochastic P`, supplied state-contingent
expenditure `e s > 0`, state-contingent spending `spend θ d s =
θ * e s` and quantity `qty θ p d s = θ * e s / p`. Three
quantifiers are kept separate throughout, per wave discipline:
pathwise (every state/history), in expectation (Stage 1040
one-step `expect`), stationary-law (Stage 1110/1041 laws). No
almost-sure claim anywhere. `γ` is the compute exponent of
Stage 1167, supplied by name at the Stage 1169 citation; no
curvature parameter appears in this stage, so the `γ` collision
with Stage 1111 does not arise here.

**Supplied:** kernel `P`, expenditure states `e s`, taste share
`θ`, price `p`, firm technology `A α γ` and state-contingent
stocks `K s, L s`. Nothing about the shock law is derived.
**Derived:** admissibility, statewise clearing (both legs),
stationary mean and two-state form, persistence rate, overload
mass, degenerate recovery, two NEGATIVE boundaries.

## Results

- `DemandShock`, `spend`, `qty`, `meanSpend`: the shock object
  and state-contingent demand objects. No new kernel, expectation
  or admissibility definition (Stage 1040 language only).
- `demand_admissible` (pathwise): the demand policy
  `fun t h => spend θ d (h t)` is `Admissible`
  (Stage 1040 `markov_admissible`) — demand at `t` uses no future
  information.
- `clearing_statewise` (pathwise): in every state, `qty θ p d s`
  is the derived household optimum at expenditure `e s` and
  `p * qty θ p d s = spend θ d s` (Stage 1172 `demand_derived`
  per state, named arguments). Clearing is state by state, not
  on average.
- `firm_leg_statewise` (pathwise): in every state,
  `p * Cstar A α γ (K s) (L s) p = γ * Y A α γ (K s) (L s)
  (Cstar …)` (Stage 1169 `demand_derived` per state, `γ` by
  name).
- `stationary_mean_demand` (stationary-law): a stationary law
  exists (Stage 1110 `exists_stationary`, kernel supplied by
  name) and `meanSpend μ θ d = θ * ∑ s, μ s * e s`. Existence
  only; uniqueness not claimed.
- `two_state_mean_demand` (stationary-law): two-state mean
  spending is Stage 1041 `mean` of the spending levels, weights
  `q / (p + q)`, `p / (p + q)` (Stage 1041 `stationary_mean`).
- `persistence_gap` (in expectation): expected-spending gap to
  the stationary mean is multiplied by `(1 - p - q) ^ n` after
  `n` steps (Stage 1041 `iterate_gap`), and expected spending
  converges to the stationary mean when `0 < p + q < 2`
  (Stage 1041 `converges`). Stated for spending levels `a, b` at
  good-state probability `x`; instantiate `a, b` by
  `spend θ d 0, spend θ d 1`.
- `spending_not_quantity_stochastic` (in expectation): two
  prices give equal expected spending `p * E[qty]`, different
  expected quantities, and different quantities in every state
  (Stage 1172 `spending_not_quantity` statewise). Budgeting in
  spending units misstates physical load.
- `overload_probability_mass` (stationary-law, then pathwise):
  stationary mean arrivals above capacity `C` imply a
  positive-mass state with arrivals above `C` (mean argument);
  on histories with arrivals exceeding capacity by `ε` every
  date, backlog grows at least linearly (Stage 1152
  `persistent_overload_diverges`, all section-implicit paths
  supplied by name). Arrivals `a` general; instantiate by
  `qty θ p d ·` for the demand leg. Pathwise divergence only,
  no a.s. claim.
- `degenerate_recovers` (regression, wave discipline 5):
  constant expenditure recovers deterministic Stage 1172 demand
  — mean spending `θ * e₀` under any law, quantity
  `computeDemand θ p e₀` in every state.
- `mean_demand_not_demand` (NEGATIVE): stationary-mean spending
  can clear (`meanSpend μ 1 d = 1 * 2`) while spending clears in
  no state — two-state example, both states miss in opposite
  directions. Mean clearing is not clearing.
- `flip_demand` (NEGATIVE): `p = q = 1` expected spending
  alternates forever, no limit from a non-stationary start
  (Stage 1041 `no_convergence_flip`).

- `witness_clearing_statewise`: `clearing_statewise` applied by name
  at `θ = 1 / 2`, `p = 2`, two-state kernel
  `MarkovShocks.kernel (1 / 2) (1 / 2)`, constant expenditure `4`.
- `clearing_statewise_NEGATIVE_dropping_hθ1` (NEGATIVE): same price
  and shock, `θ = 1`, dropping only `hθ1 : θ < 1`; derived goods
  demand is `0`, so the headline conclusion fails.

13 theorems, each with `#print axioms`; no sorry/admit. Label PARTIAL
matches the formal header. Backfill additions
(`witness_clearing_statewise`,
`clearing_statewise_NEGATIVE_dropping_hθ1`) were not compiled in this
round and no CI verdict for them is in evidence; qualified
`#print axioms` lines are present, but their audit output is not in
evidence.

## Design corrections

- Design theorem 5 said "lifted through `expect_mono` strict
  form"; Stage 1040 has no strict `expect_mono`. Proved instead
  by factoring `E[qty] = (θ / p) * E[e]` through `expect` and
  positivity of `E[e]` (some state has positive transition
  mass, expenditure positive everywhere), with Stage 1172
  `spending_not_quantity` cited for the statewise conjunct.
- Design theorem 4's "convergence iff `0 < p + q < 2`" is stated
  as the forward direction only: at `x = pstar` expected
  spending is already at the mean and converges for any kernel,
  so the iff as stated is false. The failure direction is the
  `flip_demand` NEGATIVE at `p = q = 1`.
- `degenerate_recovers` added per wave discipline 5 (every
  stage generalising a deterministic result carries the
  constant-shock recovery); the 1187 design section did not
  list it explicitly. Declaration count was therefore 11
  theorems against the design's 8–10 estimate, before the backfill
  witness/NEGATIVE pair brought it to 13.
- Firm leg stated with state-contingent stocks `K s, L s`
  (design definitions carried only the household leg); the
  identity is Stage 1169's per state, nothing new is derived
  about `K, L` dynamics.

## Not claimed

Endogenous price formation under shocks (price supplied, does
not respond to the state); uniqueness of stationary demand;
convergence outside the two-state case; almost-sure statements
of any kind; CRRA stochastic demand (household leg is Stage
1172 log demand; CRRA enters Wave 5 through saving signs);
any number about a real economy. Infrastructure for stochastic
dispatch (1191) and the restricted stochastic owner–worker
economy (1193/1196), not a closed economy — hence PARTIAL.
