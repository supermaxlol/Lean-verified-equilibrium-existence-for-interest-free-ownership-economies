# Stage 817 — EnergyFundEquilibrium (capstone: an energy-to-compute fund financed by ownership)

Status: PROVED

File: [`formal/EnergyFundEquilibrium.lean`](../../formal/EnergyFundEquilibrium.lean) (4 theorems; imports `ObsolescenceReserve`, `NetFX`, `AllocationVote`, `CurrencyMismatch`). Status: **compiled** for the pre-backfill release version only (fresh build of the release in CI: 0 errors, 0 warnings, 2 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx); the backfill declarations below were not compiled in this round and their axiom-audit output is not in evidence.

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

## Backfill

`energy_fund_witness` applies `fund_equilibrium` by name in the `Unit` model (one use, one member) at `y = 2`, `r = 1 / 2`, `δb = 1`, `K0 = 10`, `Q = 2`, `M = 8`, `ρ = 1 / 2`, `E = 1`, and `debt_contrast` by name in the same parameters with debt service `D = 11`. `fund_equilibrium_without_feasible_share_NEGATIVE` drops the named hypothesis `hQM : Q ≤ M` of `fund_equilibrium` in the same model (`Q = 16`, `M = 8`): the share `Q / M = 2` is infeasible and part (b) fails. Qualified `#print axioms` lines for both are in the source; they were not compiled in this round and audit output is not in evidence. Label check: the formal header carries no explicit PROVED/PARTIAL label, so the note's Status: PROVED has no header label to align to — mismatch flagged, label retained for the proved headlines.
