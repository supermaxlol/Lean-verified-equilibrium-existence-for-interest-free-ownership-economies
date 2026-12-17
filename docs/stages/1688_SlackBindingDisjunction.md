# Stage 1688 -- SlackBindingDisjunction

# Slack/binding disjunction (Stage 1688)

Roadmap closure 1667--1696, Milestone 48, Stage 1688:
`SlackBindingDisjunction`. Integrated in v2.34. Classified COMPOSE/BRIDGE by the overlap audit: Stage
1320 `clearing_regimes` is the disjunction; the new content is
exclusivity and the rent-sign dichotomy, i.e. the disjunction is a
partition, so regime case analysis in later stages is exhaustive
and non-overlapping.

**Results.** `slack_xor_binding`: every clearing tuple is slack
(price at unit cost, zero rent, quantity within capacity) or
binding (price above unit cost, all operators at capacity,
quantity equal total capacity, positive rent), and not both.
`rent_sign_dichotomy`: rent is zero in slack, positive in binding.

**Built on.** Stage 1320 `clearing_regimes` and `witness_clearing`
composed in proof.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Primitives and a clearing tuple `h` | Supplied |
| Regime disjunction | Derived (Stage 1320) |
| Exclusivity of the regimes; rent sign by regime | Derived here |
| Which regime occurs at given primitives | Determined by Stage 1320 existence/uniqueness (1687), not by this partition alone |
| Regime of a Stage 1321 tuple date | Not claimed |

**NEGATIVE.** `binding_not_slack_NEGATIVE`: the Stage 1320 binding
witness has price `2 ≠ 1 = unit cost`, so the slack pin does not
clear every economy; quoting the pin as the general price fails
exactly in binding.

**Non-vacuity.** `witness_concrete`: the binding witness satisfies
the binding disjunct with rent `1 / 4`.

**Status: PROVED (COMPOSE/BRIDGE).** Slack/binding is a partition
of clearing with rent sign attached. The Stage 1656 unit-cost pin
is thereby located as one cell of a partition, not the price
theorem.

**Not claimed.** A slack witness at the binding primitives, or
regime selection dynamics.

Strict witness: `headline_witness` applies the headline at the concrete binding clearing tuple. Strict NEGATIVE: `price_below_cost_drop_NEGATIVE` drops clearing at price below unit cost.
