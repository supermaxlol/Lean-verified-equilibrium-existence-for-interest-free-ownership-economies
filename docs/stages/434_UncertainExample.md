# Stage 434: worked example under uncertainty, comparing alternative governance rules

Status: PROVED

File: [`formal/UncertainExample.lean`](../../formal/UncertainExample.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 15 clean audits).

The economy is the one from stage 423: three households, a farm and a workshop. Date 2 is uncertain, with two states of equal probability:
- good state: no loss;
- bad state: a workshop loss of 14.

## Results (exact, in both states)

**Pro-rata payouts**

| | Payouts |
|---|---|
| Good state | (10, 11, 9) |
| Bad state | (10, 9, 7) |
| Expected | (10, 10, 8) |
| Expected total | 28 |

**Rule A: equal split instead of pro rata**
- Payouts are (10, 10, 10) in the good state and (26/3, 26/3, 26/3) in the bad state.
- Total log welfare is strictly higher in **both** states.
- Equal split pays less than the pro-rata claim:
  - household 1 gets 10 instead of 11 in the good state;
  - household 0 gets 26/3 instead of 10 in the bad state.

**Rule B: workshop reserve 0 instead of 4**
- In the bad state the owners bear 8 instead of 4, and payouts fall to (10, 7, 5).
- The good state does not change.
- The reserve moves loss from the owners to a funded buffer. It does not remove the loss.

**Reinvestment**
- In every state, farm shares after reinvestment sum to 1.
- Next-date resources stay positive in all three cases (good state; bad state with reserve 4; bad state with reserve 0).

These numbers are an illustrative fixture, not data about any real enterprise.
