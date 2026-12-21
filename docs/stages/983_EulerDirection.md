# Stage 983: EulerDirection (which way consumption moves along an Euler path)

Status: PROVED

File: [`formal/EulerDirection.lean`](../../formal/EulerDirection.lean) (7 audited declarations; imports Mathlib, `RamseySufficient`). Not compiled in this backfill round; no CI verdict in evidence.

Setting of Stage 980, with `0 ≤ δ` and `0 < β < 1`.

* `mpk_anti`: the marginal product `α A K^(α-1)` strictly falls as `K` rises.
* `beta_R_gt_iff`: for `K > 0`, `β R(K) > 1` exactly when `K < K*_δ`.
* `beta_R_lt_iff`: `β R(K) < 1` exactly when `K > K*_δ`.
* `cons_rises_iff`: along any path that satisfies the Euler equation with positive consumption,
  consumption rises from `t` to `t+1` exactly when `k_{t+1} < K*_δ`.
* `cons_falls_iff`: and falls exactly when `k_{t+1} > K*_δ`.

So below the patient stock the holder postpones consumption and builds capital; above it, it
consumes more now. This is the direction field of the Ramsey phase diagram.

## Not claimed

That an Euler path from a given `K_0` converges to `K*_δ` (the saddle path is not constructed here).

## Backfill audit

Witness: `beta_R_gt_iff_witness` applies `beta_R_gt_iff` by name at
`α = 1 / 2`, `A = 1`, `β = 1 / 2`, `δ = 0`, `K = 1 / 16`, below the
patient stock `1 / 4`. NEGATIVE: `beta_R_gt_iff_NEGATIVE` drops the
single named hypothesis `hα1` (`α < 1`) in the same model with
`α = 2`; there `1 / 16` is below the patient stock `1 / 2` but
`β R(K) = 9 / 16` is not above `1`, so the equivalence fails.
Label: the formal header carries no explicit status label, so the note
label PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
