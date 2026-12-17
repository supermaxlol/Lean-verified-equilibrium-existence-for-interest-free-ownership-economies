# Stage 1695 -- PriceViabilityJoin

# Price-viability join (Stage 1695)

Roadmap closure 1667--1696, Milestone 48, Stage 1695:
`PriceViabilityJoin`. Integrated in v2.34. Classified COMPOSE by the overlap audit. Stage 1656
joins kernel-selected viability with the unit-cost pin at one
tuple; Stage 1320 gives the general clearing price at named
primitives; Stage 1324 gives the viability kernel good and
maximal. This stage joins general price with viability in one
statement and names the remaining identification gap exactly:
the clearing tuple is not identified with a kernel path date.

**Results.** `price_viability_join_PARTIAL`: the successor
viability kernel is good and maximal (Stage 1324 composed), and
at named compute primitives a clearing tuple exists with general
price -- floor, regime, uniqueness (Stage 1320 composed).

**Built on.** Stage 1324 `kernel_good`, `kernel_maximal`,
`feasible_not_viable_kernel`, `kernel_nonempty_witness`; Stage
1320 `endogenous_clearing_exists`, `clearing_price_floor`,
`clearing_regimes`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Tuple parameters/menu/bounds; compute primitives/capacities | Supplied, separately |
| Kernel good and maximal | Derived (Stage 1324) |
| General clearing price at compute primitives | Derived (Stage 1320) |
| Identification of compute primitives with a kernel path date's primitives | Not supplied, not claimed -- the join residual |
| Binding price inside the Stage 1656 tuple | Not claimed |

**NEGATIVE.** `feasible_not_viable_NEGATIVE`: a domain-feasible
zero-hours state is outside the kernel (Stage 1324). Viability
selection is load-bearing; price clearing at primitives does not
select viable initial states.

**Non-vacuity.** `witness_concrete`: kernel inhabited at unit
stocks (Stage 1324) and binding clearing inhabited (Stage 1320).

**Status: PARTIAL (COMPOSE).** General price and viability now
stand in one statement with the identification gap named. Closing
it needs a theorem feeding binding-regime prices into the tuple
selection, which no stage here supplies.

**Not claimed.** Same-tuple binding price, or viability of
clearing-tuple states.

Strict witness: `headline_witness` applies the headline at stationary parameters, witness menu and bounds, and concrete clearing primitives. Strict NEGATIVE: `capacity_zero_drop_NEGATIVE` drops positive capacity and falsifies clearing existence.
