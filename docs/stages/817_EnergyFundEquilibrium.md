# Stage 817 — EnergyFundEquilibrium (capstone: an energy-to-compute fund financed by ownership)

Status: PROVED

File: [`formal/EnergyFundEquilibrium.lean`](../../formal/EnergyFundEquilibrium.lean) (2 theorems; imports `ObsolescenceReserve`, `NetFX`, `AllocationVote`, `CurrencyMismatch`). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 2 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Proved

**`fund_equilibrium`.** Suppose the fund:

- retains at least `r* = δ̄ / y` of cash flow;
- gives the foreign investor the share `β* = Q / M`, which is feasible because `Q ≤ M`;
- allocates energy to a value-maximising allocation, which exists by 815.

Then all of the following hold at once:

- **(a)** Productive capacity never falls below its starting level, along every depreciation path bounded by `δ̄` (812).
- **(b)** The investor's expected receipts are exactly `Q`, and the expected surplus kept at home is `M − Q ≥ 0` (813).
- **(c)** Every member weakly prefers the chosen allocation to every feasible one, so there is no dissent (816).
- **(d)** In every state, whatever the revenue and whatever the exchange rate, the ownership claim leaves no shortfall,
  so the fund never defaults (807, 810).

**`debt_contrast`.** Finance the same project with a fixed debt service `D > (y − δ̄) K0` instead, and its capacity runs
out at a finite date (812).

## How the plan's four gaps are closed

| Gap | Where it is closed |
|---|---|
| Debt vs ownership under the same shock | 807–810 |
| Hardware obsolescence | 811–812 |
| Foreign-exchange condition | 813–814 (with 810) |
| Competing energy uses | 815–816 |

## Not claimed

- This theorem puts together results already proved. It adds no market-clearing argument across many funds.
