# Stage 1726 -- TatonnementComputePrice

# Tâtonnement for the compute price (Stage 1726)

Integrated in v2.34. Stage 1690 proved the Stage 1388
scalar revision map has clearing as its unique fixed point and
contracts the gap in one step inside the stability band; it named
discovery dynamics for the Stage 1320 compute price as the gap.
This stage proves the limit statement and then applies the kill
criterion to the compute-price identification.

**Results.** `tatonnement_tendsto_clearing`: inside the full band
`0 < adjustmentSpeed * (demandSlope + supplySlope) < 2`, iterated
Stage 1388 revision converges to the clearing price from every
starting price (composing Stage 1388 `tatonnement_dynamics` gap
formula). This extends Stage 1690's one-step contraction, which
only covered the no-overshoot sub-band `< 1`, to the overshooting
sub-band `1 < · < 2` as well.
`compute_price_tatonnement_PARTIAL`: given a Stage 1320
`FactorPriceClearing` tuple with price `p` (slack at unit cost or
binding above it, by Stage 1320 `clearing_regimes`) and a Stage 1388
market *calibrated* so its clearing price is `p`, revision converges
to `p`.

**Kill criterion applied.** The calibration
`demandIntercept = supplyBase + (demandSlope + supplySlope) * p`
is a new supplied condition that encodes the target price `p`
itself: Stage 1320 compute demand `Cstar` is nonlinear in price
(Stage 1169 `demand_strictAntiOn_price`), and no base theorem
identifies its excess demand with the linear excess of Stage 1388.
Deriving the linear schedules from compute primitives would need
exactly that supplied identification, so the compute-price claim is
labelled PARTIAL and stops there. This stage does not conjoin the
scalar convergence and the compute clearing into a claim that
tâtonnement discovers the compute price endogenously.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Stage 1388 market schedules, slopes positive, adjustment speed in band | Supplied (base hypotheses) |
| Stage 1320 clearing tuple and its price `p` | Supplied tuple; regime (slack/binding) derived by `clearing_regimes` |
| Calibration of demand intercept to `p` | **Supplied; encodes the target. Kill criterion: PARTIAL** |
| Convergence of iterated revision to clearing price in the full band | Derived |
| Endogenous discovery of the Stage 1320 price from compute excess demand; nonlinear tâtonnement on `Cstar p - ∑ cap` | Not claimed |

**NEGATIVE.** `calibration_not_derived_NEGATIVE`: shifting the
demand intercept by `demandSlope + supplySlope` (same slopes, same
speed, same supply) moves the tâtonnement limit by exactly `1`, so
the compute price alone does not determine the market whose
revision would discover it. `speed_band_sharp_NEGATIVE` restates
Stage 1388 `adjustment_instability_NEGATIVE`: at twice the critical
speed the gap flips at unchanged magnitude, above it the gap grows,
at zero speed the price never moves.

**Non-vacuity.** `witness_concrete`: Stage 1388 witness market,
band value `1 / 2`, revision from any start converges to `20`.

**Strict witness/NEGATIVE.** `headline_witness` applies the compute-price headline at the binding-regime clearing witness with price `2` and a market calibrated to `2`. `speed_band_drop_NEGATIVE` raises the witness market speed to `2/5`, so the band value is `2`, dropping the strict band hypothesis; revision from `0` does not converge to `20`. Hollow leg named: the calibration hypothesis encodes the target price and is supplied, as stated.

**Status: PARTIAL.** Scalar tâtonnement convergence is proved in
the full stability band; its application to the compute price is
calibration-conditional, and the calibration is supplied, not
derived.
