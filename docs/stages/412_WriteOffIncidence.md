# Stage 412 (draft): who bears the write-off

Status: PROVED

File: [`formal/WriteOffIncidence.lean`](../../formal/WriteOffIncidence.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Model
A supplier delivers an input that costs `c > 0` now, and the enterprise owes it a price `P` later. In state `s`, which has probability `π s`, the enterprise can pay at most `R s ≥ 0`. The supplier then receives `min P (R s)` and writes off `max (P − R s) 0`. Suppliers are competitive, so they earn zero expected profit.

## Results
- `price_exists`: if expected capacity `∑ π s R s` covers `c`, a zero-profit price exists. The proof uses the intermediate value theorem.
- `markup_eq_expected_writeOff`: at any zero-profit price, `P − c` equals the expected write-off. Realised write-offs fall on the supplier, but the owners pay for them in expectation through the price.
- `rationing`: if expected capacity is below `c`, no price works, and a competitive supplier does not deliver.
- Example: two equally likely states, with capacity 12 and 0, and cost 4. The price is 8, and the expected write-off and the markup are both 4.

## Scope
This is a debt-like trade-credit contract. The stage says who bears a write-off and how it is priced. It does not say such contracts are unnecessary.

Not modelled: risk-averse suppliers, strategic default, renegotiation, and priority among several creditors.
