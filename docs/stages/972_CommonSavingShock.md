# Stage 972: CommonSavingShock (a common shock to saving does not move ownership)

Status: PROVED

File: [`formal/CommonSavingShock.lean`](../../formal/CommonSavingShock.lean) (4 audited declarations; imports Mathlib, `ConstrainedShares`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Households save the fractions `θ_t κ_i`: a common factor `θ_t ≠ 0` that may change every period,
times a fixed individual pattern `κ_i`.

* `saveStep_scale`: the saving step depends on the `κ_i` only through their ratios.
* `stepK_scale`: the same for saving followed by issuance.
* `path_scale`: the whole ownership path under `θ_t κ` equals the path under the fixed `κ`.
* `fixed_scale`: a split is stationary under `θ κ` exactly when it is stationary under `κ`.

So booms and slumps that raise or cut everyone's saving rate in the same proportion leave the
ownership path unchanged. Only differences in saving behaviour move shares.

## Not claimed

Anything about shocks that hit households in different proportions.
