# Stage 1690 -- PriceDiscoveryFixedPoint

# Price discovery fixed point (Stage 1690)

Roadmap closure 1667--1696, Milestone 48, Stage 1690:
`PriceDiscoveryFixedPoint`. Integrated in v2.34. Classified COMPOSE/BRIDGE by the overlap audit. Stage
1388 `EndogenousPriceDiscovery` proves clearing existence,
uniqueness and tatonnement dynamics in the scalar linear market;
the new content is the fixed-point characterisation of the
revision map: clearing price is its unique fixed point at nonzero
adjustment speed, so price discovery and clearing coincide exactly
there.

**Results.** `clearing_is_unique_fixed_point`: at positive slopes
and nonzero speed, `nextPrice m p = p ↔ p = clearingPrice m`, and
excess demand vanishes exactly at that price.
`gap_contraction`: inside the stability band one revision strictly
shrinks the gap (Stage 1388 composed).

**Built on.** Stage 1388 `clearing_existence_uniqueness`,
`tatonnement_dynamics`, `adjustment_instability_NEGATIVE`,
`witness_concrete`, composed in proof; `nextPrice`/`excess`
unfolded for the fixed-point equivalence.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Market schedules, slopes positive, speed nonzero | Supplied |
| Fixed point = clearing price, uniqueness, excess sign | Derived |
| Convergence from arbitrary speed | False; NEGATIVE |
| Discovery in the compute market of Stage 1320 | Not claimed; scalar linear market only |
| Real-market discovery | Not claimed |

**NEGATIVE.** `speed_destroys_discovery_NEGATIVE`: at twice the
critical speed revision flips the gap at unchanged magnitude and
never reaches clearing from off it; at zero speed price never
moves despite nonzero excess (Stage 1388). The fixed point exists
regardless; reaching it is speed-conditional.

**Non-vacuity.** `witness_concrete`: Stage 1388 witness market,
clearing price `20`, quantity `80`, excess zero there.

**Status: PROVED (COMPOSE/BRIDGE).** Price discovery's fixed point
is exactly clearing in the scalar market. This does not give
discovery dynamics for the Stage 1320 compute price; that gap is
named, not closed.

**Not claimed.** Tatonnement in the joint tuple, or stability at
arbitrary adjustment speed.

Strict witness: `headline_witness` applies the headline at the witness market. Strict NEGATIVE: `speed_zero_drop_NEGATIVE` drops nonzero adjustment speed in the same market.
