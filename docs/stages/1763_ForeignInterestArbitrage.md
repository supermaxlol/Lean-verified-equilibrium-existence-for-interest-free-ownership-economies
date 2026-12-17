# Stage 1763 -- ForeignInterestArbitrage

# Foreign interest arbitrage (Stage 1763)

Integrated in v2.34. Gap-sweep-2 stage
(`GAP_SWEEP2_1759_PLUS.md` §4): interest-bearing foreign inflow
against the interest-free regime, composing the exact published
base `CrossBorderOwnershipAndSettlement` (Stage 1404; trade /
exchange-rate / open-economy legs 1402, 1403, 1406 and the 1731
bridge are cited, not reproved). No equilibrium predicate is
redefined and no neighbouring stage is imported.

**Headline.** An extra foreign inflow `extra` (foreign currency)
is not free funding: it raises the overall balance by exactly
`extra` unless offset, and the exact offset is a repatriation
obligation of `extra` foreign currency, i.e. `nominalRate * extra`
at home (`inflow_offset_by_repatriation`, composing
`CrossBorderOwnershipAndSettlement.balance_of_payments` and
`investment_flows`). So an interest-bearing inflow that must be
serviced and repaid enters the interest-free regime only together
with an equal counterpart outflow; the arbitrage has no
balance-of-payments free lunch. The split of that obligation into
principal versus foreign interest is not separated here.

**Kill criterion applied.** The foreign interest rate, the supply
of foreign capital, any capital-flow control, and the
identification of these flows with the Stage 1656/1716 joint
tuple would each be a new supplied field; they are labelled
PARTIAL below and the stage stops there.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Cross-border system fields (flows, rate, reserves) | Supplied (base structure) |
| Extra inflow `extra`, positivity of `nominalRate` | Supplied hypotheses |
| Exact counterpart obligation `nominalRate * extra` | Derived in-proof from the named base theorems |
| Foreign interest rate / inflow supply / sudden-stop dynamics; identification with joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `inflow_without_offset_NEGATIVE`: at zero overall
balance, a positive extra inflow with no offsetting repatriation
or trade surplus makes the overall balance strictly positive --
external balance cannot be kept while absorbing the inflow for
free.

**Non-vacuity.** `witness_concrete`: base witness overall balance
is `40`, and `50` after an extra inflow of `10`.

**Strict witness/NEGATIVE (fix pass).** `headline_witness` applies the headline at the base witness system with extra inflow `10`. `offset_drop_NEGATIVE` drops the repatriation offset in the same system and inflow; the balance moves from `40` to `50`, so the invariance leg is false. This is an offset-condition drop, since the only headline hypothesis is the positive nominal rate. No hollow leg identified in the headline conclusion.

**Status: PARTIAL.** The counterpart-obligation identity is exact;
the foreign-rate, capital-supply and tuple-identification
residuals above are not discharged.
