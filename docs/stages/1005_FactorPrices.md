# Stage 1005: FactorPrices (factor prices away from the stationary state)

File: [`formal/FactorPrices.lean`](../../formal/FactorPrices.lean) (10 audited declarations; imports Mathlib, `LabourCapitalCRS`). Not compiled in this backfill round; no CI verdict in evidence. Label: **PROVED** for the claims above.

Output is `Y = A K^α L^(1-α)` with `0 < α < 1`, `A > 0`, capital `K > 0` and labour `L > 0`.
Stage 966 worked with capital per unit of labour `k = K / L` at the stationary state. Here `K`
and `L` are any positive numbers. The wage and the rent are

  `wage = (1 - α) A K^α L^(-α)` and `rent = α A K^(α-1) L^(1-α)`.

* `hasDerivAt_L`: the wage is the derivative of output in `L`.
* `hasDerivAt_K`: the rent is the derivative of output in `K`.
* `euler`: `wage · L + rent · K = Y`. Paying each factor its marginal product uses all output.
* `prices_pos`: the wage and the rent are positive.
* `wage_strictAntiOn_L`: with `K` fixed, the wage falls strictly as labour rises.
* `wage_strictMonoOn_K`: with `L` fixed, the wage rises strictly with capital.
* `homogeneous`: scaling `K` and `L` by the same `c > 0` leaves the wage and the rent unchanged.
  So both depend on `K` and `L` only through `K / L`.

Stage 966 (`LabourCapitalCRS.exhaust`) has the exhaustion identity written in terms of `k`. The
derivatives, and the identity written directly in `K` and `L`, are new here.

## Not claimed

Any choice of `K` or `L`. Both are given. Stage 1006 sets `L` by the labour market for a given `K`.

## Backfill audit

Witness and NEGATIVE were already in-file, so the formal file is
unchanged in this round; only this note's count and imports were
corrected (10 audited declarations, including `output_eq`,
`witness_euler` and `prices_pos_NEGATIVE`; imports Mathlib and
`LabourCapitalCRS`). Witness: `witness_euler` applies `prices_pos`
and `euler` by name at `A = 2`, `α = 1 / 2`, `K = L = 1`. NEGATIVE:
`prices_pos_NEGATIVE` drops the single named hypothesis `hα1`
(`α < 1`); at `α = 2` the wage is `-1`, not positive. Label: the
formal header carries no explicit status label, so the note label
PROVED is retained and flagged as unmatched in the header, not
upgraded. Not compiled in this backfill round; no CI verdict in
evidence.
