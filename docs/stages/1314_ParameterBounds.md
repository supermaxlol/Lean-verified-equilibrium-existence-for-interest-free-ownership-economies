# Stage 1314: Parameter bounds

**Status: PARTIAL.** Sign regions, boundaries and interval
propagation for the calibration-bridge predictions. No dataset,
estimator, or country claim; whether any real parameters lie in a
region is empirical and outside "proved".

## Predictions and regions (listed explicitly)

- **Collateral (1310 prediction, on primitives):**
  `collateralInvestment desired land rho = min desired (land / rho)`
  is strictly decreasing in the required collateral ratio `rho`
  on the binding region `land / rho ≤ desired`
  (`collateral_sign_region`), flat off it
  (`collateral_flat_region`), with exact kink at
  `rho = land / desired` (`collateral_boundary`).
- **Concentration (1311 prediction):** one-step return-weighted
  lender share strictly increasing in the lender return for
  interior initial shares (`lenderShare_strictMono_return`);
  rises/falls/unchanged against the initial share as the return
  gap is positive/negative/zero (`lenderShare_vs_initial`); flat
  at share boundaries 0 and 1 (`lenderShare_boundaries`). Level
  region: Stage 1262 `floor_bounds_top` cited in
  `floor_cap_region`.
- **Revaluation (1312 prediction):**
  `revaluationInvestment desired chi land = min desired (chi * land)`
  strictly increasing in land value only on the binding region
  (`revaluation_sign_region`); exact zero response on the
  non-binding region (`revaluation_flat_region`); kink at
  `chi * land = desired` (`revaluation_boundary`). A null
  revaluation response is consistent with the flat region; it
  does not select it (Stage 1313).
- **Elasticity (1169):** `elasticity gamma = -(1 / (1 - gamma))`
  negative for `gamma < 1`, positive for `gamma > 1`
  (`elasticity_sign_region`), degenerate at `gamma = 1`
  (`elasticity_boundary`). Stage 1169 `demand_scaling` carries
  no `gamma < 1` hypothesis, so the region is a real restriction.
- **Expenditure share (1172):** share equals `theta` as a
  formula (cited `theta_endogenous_share`), in `(0, 1)` only for
  `theta ∈ (0, 1)`; at `theta = 2` the formula returns 2
  (`share_region`).

## Interval propagation (Stage 1092 form)

`capacity_box_binding` / `capacity_box_flat`: a pledgeability–land
parameter box wholly in the binding (resp. flat) region keeps the
sign (resp. zero response) at every point, via
`IntervalParameters.mul_mem_nonneg`.

## NEGATIVE results

- `sign_region_not_point` (headline): at `gamma = 2`, outside the
  elasticity region, Stage 1169 `demand_scaling` itself gives
  demand doubling when price doubles. A prediction without its
  region is unfalsifiable in the bad way.
- `box_straddling_boundary`: a box straddling the collateral
  boundary contains binding and flat points, so interval
  uncertainty crossing the boundary determines no sign.

## Witness parameters (inside / boundary / outside)

`parameter_bounds_witness`, all computed: collateral
`desired = 2, land = 4`, investment 2 at `rho = 1` (flat), 2 at
boundary `rho = 2`, 1 at `rho = 4` (binding); concentration
`s = 1/2, Rg = 1`, shares `1/3, 1/2, 2/3, 3/4` at
`Rd = 1/2, 1, 2, 3`; revaluation `desired = 2, chi = 1/2`,
investment `1, 2, 2` at `land = 2, 4, 8`; elasticity `-2, 0, 1`
at `gamma = 1/2, 1, 2`.

## Supplied vs derived

| Item | Supplied / derived | Source / status |
|---|---|---|
| Desired investment, land value, required collateral ratio `rho`, pledgeability `chi`, initial share `s`, lender/borrower returns `Rd`/`Rg`, `gamma`, `theta`, parameter boxes | Supplied parameters | Whether any real parameters lie in a region is empirical, not derived |
| `cappedInvestment`, `collateralInvestment`, `revaluationInvestment`, `lenderShare`, `elasticity` reduced forms | Defined/restated here on primitives | Equivalence to the Stage 1310/1311/1312 forms is proved only under the restrictions in the composition update below (`own = 0`, `sought = desired`, non-negativity so the `max 0` floor does not bind; Stage 1311 only at `Rd = Rg + g`). Outside those restrictions the sign regions apply to the reduced forms as stated, with no identification claimed |
| `IntervalParameters.mul_mem_nonneg`; `demand_scaling`, `demand_strictAntiOn_price`, `cstar_pos`; `theta_endogenous_share`; `floor_bounds_top` | Supplied, cited | Stages 1092, 1169, 1172, 1262, grep-verified |
| Collateral, concentration, revaluation, elasticity and expenditure-share sign/flat/boundary regions; `floor_cap_region` | Derived here | Proved as stated for the reduced forms above |
| `capacity_box_binding`, `capacity_box_flat` | Derived here | Interval propagation in the Stage 1092 form |
| `sign_region_not_point`, `box_straddling_boundary` (NEGATIVE), witness values | Derived here | Sign reversal outside the region and the straddling box; inside/boundary/outside numbers computed |

## Built on / not claimed

Built on Stages 1092, 1169, 1172, 1262 (cited, grep-verified).
Stages 1310–1312 are now imported and composed under the
restrictions in the composition update below; Stage 1300 is
not imported and no constant from it is asserted. Not claimed: that
any real parameters lie in any region, regime identification
(1313), any estimate or sampling statement.

## Priority 1 and 3 fix

NEGATIVE replaced. `strict_sign_needs_binding_NEGATIVE` stays inside the elasticity region. It drops binding or interior share only. `sign_region_not_point` is now an off-region formula remark. It is not counted as the in-model NEGATIVE. Reduced-form equivalence is proved only under the restrictions in the composition update below. Status remains PARTIAL.

## Composition update: Stages 1310, 1311 and 1312 imported and used

Stages 1310, 1311 and 1312 are now imported and composed.
`collateralInvestment_eq_stage1310` and
`collateral_antitone_of_stage1310` identify the collateral form
with Stage 1310 at own funds zero, amount sought equal to
desired investment, and non-negative desired investment and
land, and apply Stage 1310 `investment_antitone_requirement`.
`lenderShare_eq_stage1311` and
`lenderShare_strict_gap_of_stage1311` identify the lender share
with Stage 1311 at lender return `Rg + g` and apply its
`lenderShare_strict_gap`. `revaluationInvestment_eq_stage1312`
and `revaluation_strict_of_stage1312` identify the revaluation
form with the Stage 1312 investment form at own funds zero and
non-negative capacity, and apply Stage 1312 `binding_response`.
Outside those restrictions no identification is claimed. Label
remains PARTIAL.

## Backfill pair

`witness_capacity_box_binding_backfill` applies
`capacity_box_binding` by name at desired investment 2 with
pledgeability `1/2` and land 2 pinned in degenerate boxes.
`negative_capacity_box_binding_without_hbox_backfill` keeps
`hchil`, `hlandl`, `hchi` and `hland` with land pinned at 8,
drops only `hbox` (`chih * landh ≤ desired`), and revaluation
investment is capped at desired investment rather than equal
to capacity. The existing NEGATIVEs and
`parameter_bounds_witness` remain as stated; label remains
PARTIAL, no claim upgraded.
