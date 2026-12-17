# Stage 1689 -- FactorPricesDerived

# Factor prices derived (Stage 1689)

Roadmap closure 1667--1696, Milestone 48, Stage 1689:
`FactorPricesDerived`. Integrated in v2.34. Classified COMPOSE/BRIDGE by the overlap audit. Stage
1005 `FactorPrices` derives wage/rent as marginal products with
Euler exhaustion in the two-factor economy; Stage 1320
`clearing_identities` derives positive wage/rent and exhaustion in
the compute-augmented economy. This stage joins them as a bridge:
factor prices are derived objects in both, and the two economies
are not identified with each other.

**Results.** `factor_prices_derived`: two-factor wage/rent are
derivatives of output, positive, and exhaust output; at a
compute-augmented clearing tuple wage/rent are positive, factor
incomes plus compute payments exhaust gross output, and the
marginal product of compute equals its price.

**Built on.** Stage 1005 `FactorPrices.hasDerivAt_L`,
`hasDerivAt_K`, `euler`, `prices_pos`, `wage_strictAntiOn_L`;
Stage 1320 `clearing_identities`, composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives `A α K L`; compute primitives and clearing tuple | Supplied |
| Wage/rent as marginal products, positivity, exhaustion | Derived in each economy |
| Identification of two-factor wage with compute-augmented wage | Not claimed; different production functions |
| Factor prices constant across quantities | False; NEGATIVE |

**NEGATIVE.** `wage_not_constant_NEGATIVE`: wage strictly falls in
labour (Stage 1005), so at `A = 1`, `α = 1/2`, `K = 1` the wage at
`L = 2` is below the wage at `L = 1`. Factor prices are functions
of the allocation, not parameters.

**Non-vacuity.** `witness_concrete`: positive wage/rent and
exhaustion at `A = 1`, `α = 1/2`, `K = L = 1`.

**Status: PROVED (COMPOSE/BRIDGE).** Factor prices are derived,
positive and exhausting in both economies on record. The bridge
does not identify the economies; a joint-tuple factor price is
the compute-augmented one.

**Not claimed.** Equality of the two wage concepts, or factor
prices in the Stage 1024 economy beyond the clearing tuple.

Strict witness: `headline_witness` applies the headline at the concrete binding clearing tuple. Strict NEGATIVE: `alpha_two_drop_NEGATIVE` drops `α < 1` and falsifies wage positivity.
