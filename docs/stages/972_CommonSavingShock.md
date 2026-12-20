# Stage 972: CommonSavingShock (a common shock to saving does not move ownership)

Status: PROVED

File: [`formal/CommonSavingShock.lean`](../../formal/CommonSavingShock.lean) (6 audited declarations; imports Mathlib, `ConstrainedShares`). Not compiled in this backfill round; no CI verdict in evidence.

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

## Backfill audit

Witness: `path_scale_witness` applies `path_scale` by name at two
households with saving fractions `![5 / 8, 1 / 4]`, `γ = 1`, `λ = 0`,
starting split `![2 / 3, 1 / 3]` and constant common factor `θ = 2`:
doubling every saving fraction leaves the whole path unchanged.
NEGATIVE: `path_scale_NEGATIVE` drops the named hypothesis `hθ`
(`θ t ≠ 0` for every `t`) at the same parameters with `θ = 0`; after one
period household `0` holds `1 / 4` against `2 / 3` under the fixed
pattern, so the conclusion fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
