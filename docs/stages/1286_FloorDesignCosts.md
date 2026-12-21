# Stage 1286 — FloorDesignCosts

**Label: PARTIAL** (NEGATIVE-led).

## Honesty constraints carried in every statement

- The patience-weighted welfare criterion
  `patienceWelfare β y T x = ∑ i, log (y + x i * T) / (1 - β i)` is
  **supplied, not derived**: no such object existed in the base, and
  the cross-`β` scale is a normative choice (Stage 914 pattern).
- Identifying the aggregate saving share with `aggPatience β ss` is
  **not derived** (heterogeneous equilibrium does not give it;
  Stage 1249 left weights identification as a modelling choice; `ks`
  is representative-agent). `output_cost_conditional` therefore
  takes the saving share `s` as a named supplied identification and
  makes no unconditional output-cost claim.
- Constant `(γ, lam)` throughout, as in Stage 1285; date-varying
  grant-regime convergence remains open. Monotonicity of
  `aggPatience β ss` in `lam` is not in the base and is not asserted
  (endpoints only).

## Results

- `aggPatience_lt_of_interior`: interior split, some type strictly
  less patient than `i`, none more patient ⇒
  `aggPatience β ss < β i` (strict sum comparison).
- `floor_lowers_aggPatience`: active grant leg (`γ > 0`,
  `0 ≤ lam < 1`), uniquely most patient `i` ⇒ the unique stationary
  split (Stage 992 `PatienceConverge.joint_converges`, interiority
  from `limit_floor`) has aggregate patience strictly below `β i`,
  while the concentration vertex gives exactly `β i`
  (Stage 1181 `aggregate_saving_heterogeneous`).
- `output_cost_conditional`: under the supplied identification,
  capital-intensity ratio `(s / b) ^ (1 / (1 - α)) < 1` and
  consumption-share factor `(1 - s) / (1 - b) > 1`, stated together
  so neither leg is quoted alone.
- `no_output_cost_at_fixed_aggregates` (NEGATIVE): at fixed pool
  every simplex split pays out exactly the pool; the grant leg
  itself is zero-sum, output cost runs only through the saving
  channel.
- `welfare_sign_not_unambiguous` (NEGATIVE): witness split
  `![1/4, 3/4]` vs vertex `![0, 1]`, pool 1 — utilitarian log
  welfare strictly higher at the interior split for all `y > 0`
  (product `(y+1/4)(y+3/4) > y(y+1)`), patience-weighted welfare
  higher at `y = 1/10`, lower at `y = 1` (explicit log-power
  rational comparisons). No criterion-free welfare cost; Pareto does
  not rank full-payout rules (Stage 432).
- `incidence_signed`: Stage 1026 grant transfer positive exactly
  below the equal share, negative exactly above, zero exactly at
  it, summing to zero. Holders above average pay for the floor.
- `levy_alternative_incidence`: positive levy gives interior
  stationary split at `lam = 1` with signed incidence
  `τ * (1 / card I - x i)` and budget closure (Stage 1261
  `levy_interior_limit`, `levy_funds_grant`, cited). Floor vs levy
  only under a stated criterion.
- `floor_cost_witness` (non-vacuity): Stage 1285 Fin 2 split
  `β = ![1/2, 5/6]`, `ss = ![1/4, 3/4]`, stationary at `γ = 1/3`,
  `lam = 0`, interior; `aggPatience = 3/4`, gap `1/12`; conditional
  output ratio at `α = 1/2` is `9/10`, consumption-share factor
  `3/2`, consumption ratio `27/20 > 1`; welfare flip at this split.
- `floor_cost_regressions`: Stage 914 `grant_floor_value`,
  Stage 432 `full_payout_pareto` (identity-utility form),
  Stage 1260 `grant_exit_capital` aggregate clearing.

## Built on

Stage 1181 `UnequalPatienceComputeGE.aggPatience` /
`aggregate_saving_heterogeneous`; Stage 992
`PatienceConverge.joint_converges` / `limit_floor`; Stage 1285
witness split and corrected floor language (recomputed here, not
imported, since 1285 is not yet in `formal/`); Stage 1026 grant
transfer formula (transported as `grantTransfer`; the economy-object
form `DecentralWelfare.grant_transfer` is not imported); Stage 432
`GovernanceWelfare.full_payout_pareto`; Stage 914
`ConstrainedWelfare.grant_floor_value`; Stage 1260
`ZeroCapitalExit.grant_exit_capital`; Stage 1261
`LeviesAndInheritance.levy_interior_limit` / `levy_funds_grant`;
representative-agent `LabourTransition.ks`.

## Not claimed

Unconditional output cost; criterion-free welfare ranking;
floor-versus-levy superiority; monotonicity in `lam`; date-varying
regime; any number about a real economy.

## Risks for CI

Not compiled locally; CI compiles the integrated library. Main fix-forward spots:
matrix-entry `norm_num` normalisation inside `Real.log` in the
welfare witness equations; `Real.log_pow`/`push_cast` coefficient
forms; `field_simp` in the `ks` ratio; conjunction component
indices on cited bundles (checked against source:
`aggregate_saving_heterogeneous` vertex leg `.2.2.1`,
`levy_interior_limit` existence leg `.2.2.1`, `levy_funds_grant`
legs `.2.1` / `.2.2.1`, `grant_exit_capital` aggregate leg `.2.1`);
`Classical.arbitrary I` for the levy zero-share index;
unused-import lint if any import resolves only transitively (all
imports used by qualified name).

## Stricter audit fix

Old name: `no_output_cost_at_fixed_aggregates`. New name: `scalar_pool_payout_invariance`.
It is scalar pool arithmetic only. It is not an output theorem.
Witness now applies `floor_lowers_aggPatience` at witness numbers.
Witness now applies `output_cost_conditional` at witness numbers.
Old ratio arithmetic `9 / 10` and `27 / 20` is removed. Capital ratio is `81 / 100`.
Consumption-share factor is `3 / 2`. Product is `243 / 200`.
Identification of saving share with aggregate patience remains supplied.
Status remains PARTIAL. Welfare sign remains criterion dependent.

## Backfill NEGATIVE

Check-first: the witness was already present —
`floor_cost_witness` applies `floor_lowers_aggPatience` and
`output_cost_conditional` by name at the Fin 2 numbers. The
landed NEGATIVE `welfare_sign_not_unambiguous` is a
criterion-dependence exhibit, not a same-model drop of one
named hypothesis, so added
`floor_lowers_aggPatience_hl1_drop_NEGATIVE`: same `γ = 1/3`,
same `β = ![1/2, 5/6]`, same `i = 1`, dropping only
`hl1 : lam < 1` at `lam = 1`, with `hγ`, `hl0`, `hβ`, `hmax`
and `hlt` exported as still holding. The conclusion bundle
fails there: no interior stationary split exists at full pro
rata under unequal patience (Stage 1122
`OwnerWeights.interior_stationary_iff`, cited by name). The
active grant leg does the work. Label remains PARTIAL
(NEGATIVE-led); supplied welfare criterion and supplied
saving-share identification unchanged; no upgrade. Not
compiled in this round; CI is the verdict.
