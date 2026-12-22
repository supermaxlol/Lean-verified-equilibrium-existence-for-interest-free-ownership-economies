# Stage 1037: FiatNoBubble (fiat money in an infinite horizon outside overlapping generations)

Status: **NEGATIVE** for positive value of fiat money without frictions (finite households, Euler equations with equality, individual transversality), **PROVED**. **PARTIAL** for positive value: proved only when a service flow is supplied as a primitive.

File: [`formal/FiatNoBubble.lean`](../../formal/FiatNoBubble.lean) (16 audited declarations; imports Mathlib, `ForwardValuation`, `OLGMoney`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Stage 369 (`OLGMoney`) gave fiat money positive value in an overlapping-generations economy under
the Samuelson condition. The roadmap asks for positive value in an infinite horizon outside that
setting. In the stated setting the answer is **NEGATIVE**. With finitely many households who each
price money by an Euler equation with equality and each meet a transversality condition, an asset
that pays nothing has price zero at every date. Positive value is proved only under a stated
friction that acts as a dividend.

**Setting.** A price path `p_t` of an asset with dividend `d_t`. Discount factors `Q_t > 0`. The
asset is priced when `Q_t p_t = Q_{t+1} (p_{t+1} + d_{t+1})` (`Prices`). Transversality is
`Q_t p_t → 0` (`TVC`). Fiat money is `d = 0`.

**Fundamental value.**

* `unroll`: `Q_t p_t = Σ_{k<n} Q_{t+k+1} d_{t+k+1} + Q_{t+n} p_{t+n}`.
* `tvc_shift`: transversality from date `0` gives it from every date.
* `fundamental`: with `d ≥ 0`, `Prices` and `TVC`, `Q_t p_t` is the sum of discounted dividends.

**No positive value of fiat money.**

* `no_bubble` (**NEGATIVE**): `d = 0`, `Prices`, `TVC` give `p_t = 0` at every date.
* `constant_not_priced`: with `Q_t = β^t`, `β < 1`, a positive constant price violates the Euler
  equation. `euler_path`, `euler_path_not_tvc`: every Euler path is `p_0 (1/β)^t`, and a positive
  one violates transversality (`Q_t p_t = p_0`).
* `fiat_zero` (**NEGATIVE**): finitely many households, each with its own discount factors
  `Q^i > 0` that price money, holdings summing to a fixed stock `M > 0`, and each with its own
  transversality condition `Q^i_t p_t h^i_t → 0`. Then `p_t = 0` at every date. Households need
  not agree on discounting.
* `olg_contrast`: in Stage 369's economy positive value exists exactly under the Samuelson
  condition (`OLGMoney.exists_iff`). Every household there lives two periods, and infinitely many
  households hold money over time, so `fiat_zero` does not apply.

**Positive value under a stated friction** (**PARTIAL**).

* A liquidity service flow `ℓ_t`, standing for a cash-in-advance or money-in-utility friction and
  taken as a primitive, enters as a dividend. With `Q_t = β^t`, `prices_geom_iff` turns `Prices`
  into Stage 1036's recursion with dividend `β ℓ_{t+1}`.
* `service_value`: for `0 < β < 1` and bounded `ℓ`, every price with `Prices` and `TVC` is Stage
  1036's forward value of the service. `service_exists`: that value meets both.
* `constant_service`, `constant_service_pos`: a constant service `c` gives exactly the price
  `β c / (1 - β)`, positive when `c > 0`.

Status (aligned to the formal header, no mismatch): **NEGATIVE** for positive value of fiat
money without frictions: finite households, Euler equations with equality, individual
transversality. **PARTIAL** for positive value: proved only when a service flow is supplied as
a primitive.

Backfill: `witness_fiat_zero` applies `fiat_zero` by name at one household (`Fin 1`),
`Q_t = (1/2)^t`, holdings `1`, stock `M = 1`, zero price path. NEGATIVE
`fiat_zero_NEGATIVE_dropping_hT` drops the named hypothesis `hT` (transversality) in the same
model: the Euler path `p_t = 2^t` is priced, `p_0 = 1 ≠ 0`, and `Q_t p_t = 1`, so
transversality fails and the zero-value conclusion fails without `hT`.

## Not claimed

That transversality follows from household optimality here (Stage 297 derives it from position
limits in a Lucas economy; here it is a hypothesis). Bubbles under borrowing or short-sale
constraints, where Euler equations hold as inequalities. Derivation of the service flow from a
cash-in-advance or money-in-utility model. Uncertainty.
