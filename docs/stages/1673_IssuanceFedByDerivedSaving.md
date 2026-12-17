# Stage 1673 -- IssuanceFedByDerivedSaving

# Issuance fed by derived saving (Stage 1673)

Roadmap Closure 1667--1716, Milestone 46, Stage 1673:
`IssuanceFedByDerivedSaving`. Integrated in v2.34. Classified COMPOSE by the overlap audit.

Stage 1638 joined issuance supply to the derived aggregate share
but kept the supplied `e.κ` in the next-shares leg. This stage
closes that leg: under the named identifications -- supplied share
equals the derived share at aggregate patience (`hsid`, Stage
1670 object) and supplied fractions equal patience weights
(`hκid : e.κ = par.βi`, Stage 1668 derived fractions, with
`par.κ = weightsOf par` at log curvature so Stage 1318
`kappa_pinned` applies at the equilibrium tuple) -- settled
issuance at full sale equals investment, clears at the unit
price, delivers next shares by the saving step at the derived
fractions, and equals the derived share of output. The compute
equity issue clears at its no-arbitrage price and the Stage 253
unit price is pinned at the same aggregate patience. Issuance is
thus fed by derived saving at both the aggregate and household
levels in one statement.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Economy `e`, validity, full sale `e.lam = 1`, equilibrium path, date | Supplied |
| Patience/distribution, policy paths, equity issue data, price data | Supplied |
| Identifications `hsid` (share), `hκid` (fractions), `par.κ = weightsOf par`, `par.σ = 1`, vote agreement | Supplied hypotheses, named; not discharged |
| Aggregate patience bounds; next wealth at derived share | Derived (Stages 1181/1177) |
| Settled issuance = investment = derived share of output, positive | Derived (issuance settlement + `hsid`) |
| Next shares by `saveStep` at derived fractions `par.βi` | Derived (settlement + `hκid`) |
| `par.κ = par.βi`, best response singleton, successor at tuple | Derived (Stage 1318 `kappa_pinned`) |
| Equity issue clearing price; unit price pin at aggregate patience | Derived (Stages 253/equity clearing) |
| Grant regime `lam < 1` full financing | Not derived; NEGATIVE below |
| Identifications discharged; retained coordinates derived | Not claimed; M47/M49 |

**NEGATIVE.** `grant_regime_settlement_shortfall_NEGATIVE`: with
`0 < e.lam < 1` clearing bids settle only `e.lam` times
investment, strictly below investment, even though the priced
issue still delivers next shares. Derived saving finances
investment in full only at full sale.

**Non-vacuity.** `witness_concrete`: aggregate patience `5/8` at
patience `(1/2, 3/4)` equal shares, derived share `1/8` at
`α = δ = 1/2` unit capital/output, Stage 253 pin inhabited.

**Status: PARTIAL (COMPOSE).** Issuance is fed by derived saving
aggregate and household levels under the two named
identifications. Discharging those identifications is M47; the
grant boundary stands exactly as tabled.

Strict witness: OPEN. The headline needs supplied equilibrium objects `E` and `eq` with no concrete inhabitants in the imports. Hollow leg: `par.κ = par.βi` follows from the supplied identification through the definition of `weightsOf`. The settled-share leg routes through the supplied identification `hsid`. Strict NEGATIVE: `identification_drop_NEGATIVE` drops the identification at restamped witness parameters.
