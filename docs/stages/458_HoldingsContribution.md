# Stage 458: contributions that depend on current holdings

Status: PROVED

File: [`formal/HoldingsContribution.lean`](../../formal/HoldingsContribution.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Setup
- Household `i` contributes `a_i + k u_i(t)`: a fixed amount `a_i ≥ 0`, plus a fraction `k > 0` of the units it already owns (for example, reinvested payouts).
- It receives one new unit per unit contributed, so `u_i(t+1) = (1+k) u_i(t) + a_i`.

## Results
- `closed_form`, `total_form`: `k u_i(t) + a_i = (1+k)^t (k u0_i + a_i)`, and the same holds for the totals.
- `share_eq`: an exact formula for each share at every date.
- `share_limit`: `share_i(t) → (k u0_i + a_i)/(k N0 + A)`. The initial endowment never washes out; it keeps weight `k` against the fixed contributions.
- `proportional_preserves`: with no fixed contributions (`a = 0`), every share stays exactly at its starting value `u0_i/N0` at every date.

How contributions are financed decides whether initial inequality of ownership persists:
- with fixed contributions (stage 455) it washes out;
- with reinvestment in proportion to holdings it persists exactly.

This bears directly on governance: rules that fund new issues from fixed contributions reduce concentration, and rules that fund them from returns on existing holdings keep it.

## Open
- Contributions that are nonlinear in holdings.
- New units sold at a market price.

Four tests: `share_limit_witness` applies `share_limit` at `k=1`, initial units `(3,1)`, fixed part `(1,1)` (limit `2/3`, so the endowment persists) and `proportional_preserves` with zero fixed part (share `3/4`). `share_limit_NEGATIVE` keeps the initial units and zero fixed part and drops the named hypothesis `hk` (`0 < k`) at `k=0`: the share stays at `3/4`, not the formula value `0`. Composition: the contrast is stage 455, where fixed contributions alone wash the endowment out. Hollow: limits `2/3`, `3/4` and `0` are distinct computed values.
