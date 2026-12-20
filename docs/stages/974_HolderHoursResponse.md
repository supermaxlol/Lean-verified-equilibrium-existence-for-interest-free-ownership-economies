# Stage 974: HolderHoursResponse (how the holder's hours respond to workers' hours and to capital income)

Status: PROVED

File: [`formal/HolderHoursResponse.lean`](../../formal/HolderHoursResponse.lean) (6 audited declarations; imports Mathlib, `HolderFixedPoint`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 965: wage `w > 0`, capital income per unit of labour `ρ`, leisure weight
`φ > 0`, worker labour `L_w`. Total labour is `L* = w((1+φ)L_w + 1)/((1+φ)w + φρ)`.

* `hours_formula`: the holder's hours are `L* - L_w = (w - φρL_w)/((1+φ)w + φρ)`.
* `hours_fall`: with `ρ > 0`, more worker labour strictly lowers the holder's hours.
* `total_rises`: more worker labour still raises total labour.
* `total_falls_rho`: with `L_w ≥ 0`, a higher `ρ` lowers total labour (weakly).

So worker labour and holder labour are partial substitutes: the holder works less when workers
work more, because its capital income rises with total labour, but total labour still rises.

## Not claimed

Responses of the wage or of `ρ` themselves (they are taken as given).

## Backfill audit

Witness: `hours_fall_witness` applies `hours_fall` by name at wage
`w = 1`, capital income per unit of labour `ρ = 1`, leisure weight
`φ = 1`, raising worker labour from `0` to `1 / 2`: the holder's hours
strictly fall. NEGATIVE: `hours_fall_NEGATIVE` drops the named
hypothesis `hρ` (`0 < ρ`) at the same wage, leisure weight and worker
labour values with `ρ = 0`; the holder's hours are `1 / 2` in both
cases, so the strict fall fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
