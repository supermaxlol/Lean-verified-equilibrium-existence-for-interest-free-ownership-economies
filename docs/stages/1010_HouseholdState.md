# Stage 1010: HouseholdState (a canonical household state for the integrated economy)

File: [`formal/HouseholdState.lean`](../../formal/HouseholdState.lean) (20 audited declarations; imports Mathlib, `ManySaverMap`, `RamseyConcave`, `LabourAggregate`, `FactorPrices`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Result: **PROVED** (definitions and bridge lemmas).

Parts I to III built maps that each take their own inputs: the many-saver share map `stepK`
(Stages 909, 984), the resource map `fK` with depreciation (Stage 979), the labour choice
`lopt` and aggregate supply `Lsup` (Stages 1003, 1004) and the factor prices of Stage 1005.
This stage puts one state record under all of them.

**The state.** A household type carries its ownership share `s_i`, its holding `a_i`, its
number of members `μ_i` (labour endowment), its leisure weight `φ_i`, its patience `β_i` and its
saving fraction `κ_i`. An economy state is a finite family of types and the capital stock `K`.
It is valid when `0 ≤ s_i`, `0 ≤ a_i`, `μ_i > 0`, `φ_i > 0`, `0 < β_i < 1`, `0 ≤ κ_i ≤ 1`,
`K > 0`, the shares lie on the simplex, and `a_i = s_i K`.

* `wealth_sum`: holdings add up to `K`.

**The share map.**

* `savingMass_pos`, `savingMass_pos_of_all`: the saving mass `Σ κ_j s_j` is positive when one
  type with a positive share saves, and when every type saves (Stage 967's `mass_pos`).
* `nextShares_simplex`: `stepK γ λ κ s` lands on the simplex for `γ ≥ 0`, `0 ≤ λ ≤ 1`
  (Stage 909's `saveStep_simplex`, Stage 882's `issue_simplex`).
* `nextShares_sum`: the shares add up to one (Stage 984's `step_sum`).
* `nextShares_floor`: every type holds at least `(1 - λ) γ / n / (1 + γ)`.
* `advance_valid`: replacing shares by `stepK`, `K` by any `K' > 0` and holdings by `s'_i K'`
  gives a valid state. The state is closed under the share map.

**Resources and prices.**

* `resources_pos`, `resources_eq`: `fK(K) > 0`, and `fK(K)` is Cobb-Douglas output at `L = 1`
  plus `(1 - δ) K`.
* `rent_one`, `wage_one`: at `L = 1` Stage 1005's rent and wage are the `mpk` and `wage` of the
  Ramsey stages.
* `prices_pos`: both prices are positive at `L > 0`.

**Income and labour.** Dividends to type `i` are `s_i r K`; one member's non-labour income is
`m_i = s_i r K / μ_i`; its hours are `lopt(w, m_i, φ_i)`.

* `income_nonneg`, `hours_mem`: `m_i ≥ 0` and hours lie in `[0, 1)`.
* `labourSupply_eq`, `labourSupply_bounds`, `labourSupply_lt`: aggregate hours are Stage 1004's
  `Lsup` and lie in `[0, Σ μ_j)`.
* `income_exhaust`: dividends to all owners plus the wage bill equal output.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_income_exhaust`: `income_exhaust` applied by name at one type holding the whole
  enterprise (`share = wealth = mass = phi = 1`, `beta = kappa = 1 / 2`, `K = 1`), `α = 1 / 2`,
  `A = L = 1`.
* `income_exhaust_NEGATIVE_dropping_simplex`: same model with `share = wealth = 2`, dropping the
  named `simplex` hypothesis inside `Economy.Valid` (all other validity fields still hold);
  dividends are twice the rent bill, so dividends plus wages exceed output.

## Not claimed

That the saving fractions are optimal (Stage 1011) or that `K'` comes from production and
investment (Stage 1012). Labour market clearing when capital income depends on `L` through the
rent: Stage 1006 clears the labour market only for fixed non-labour income. No dynamics,
convergence or uniqueness is claimed.
