# Stage 1730 -- MoneyBankingSettlement

# Money / banking / settlement (Stage 1730)

Integrated in v2.34. Scope block 1729--1738 of
`ROADMAP_COMPLETE_1667_1758.md`. This file composes exact named
published base theorems in-proof; it redefines no equilibrium
predicate and imports no neighbouring stage. Duplicate handling:
BRIDGE only -- where the base already proves the scope statement,
this stage names and extracts it, it does not reprove it.

**Headline.** Money price return is derived, not supplied: `price t / price (t+1) = ret G μ = G / (1 + μ)` (`money_price_return`, composing `EndogenousMoney.price_return`). Settlement waterfall pays exactly `min Pool cs.sum` (`settlement_waterfall_total`, composing `DynamicSettlement.waterfall_total`), stated as a separate leg. Banking intermediation (deposit creation, reserve choice, lender-of-last-resort) has no base module; adding supplied bank balance-sheet fields to join money, settlement and the joint tuple would breach the kill criterion.

**Kill criterion applied.** Any coordinate this scope would need
beyond the named base hypotheses (a new supplied field, or an
identification of this leg with the Stage 1656/1716 joint tuple)
is labelled PARTIAL below and the stage stops there. Legs are
stated separately; unidentified tuples are never conjoined into
one equilibrium claim.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Money growth `μ`, population growth `G`, initial stock/balances; settlement pool and claims list | Supplied (base hypotheses/fields) |
| Price return `ret G μ`; waterfall total | Derived in-proof from the named base theorem |
| Banking intermediation equilibrium; identification of settlement pool with money stock or joint tuple | Not claimed; PARTIAL residual |

**NEGATIVE.** `money_growth_dilutes_NEGATIVE`: at `G = 2, μ = 1` the return is `1 ≠ 2` -- money growth dilutes the return below population growth; positive nominal growth is not a free real return.

**Non-vacuity.** `witness_concrete`: `ret 2 1 = 1` and a pool of `5` against claims `[3, 4]` settles `5` in total.

**Strict witness/NEGATIVE.** `headline_witness` applies both headline legs at unit stocks and balances, `G = 2`, `μ = 1`, `m = 1`, date `0`, pool `5`, claims `[3, 4]`. `balance_drop_NEGATIVE` sets `m = 0`, dropping `0 < m`; the price-return equality fails. No hollow leg; money and settlement legs are separate, as stated.

**Status: PARTIAL (BRIDGE).** The base leg is exact; the scope
residual named above is not discharged and must not be quoted
as closed.
