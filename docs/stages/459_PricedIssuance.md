# Stage 459: ownership issued at a market price

Status: PROVED

File: [`formal/PricedIssuance.lean`](../../formal/PricedIssuance.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 6 clean audits).

## Setup
- New units are sold at price `p_s > 0` on date `s`.
- Household `i` contributes `c_i` each date and receives `c_i/p_s` units.
- With `S_t = Σ_{s<t} 1/p_s`, it holds `u0_i + S_t c_i` of `N0 + S_t C` units.

## Results
- `share_gap` (exact): `share_i − c_i/C = (u0_i C − N0 c_i)/(C(N0 + S C))`.
- `slow_prices_wash_out`: if `S_t → ∞` (`Σ 1/p` diverges, for example bounded prices), shares tend to `c_i/C`. Endowments wash out, as in 455.
- `fast_prices_persist`: if `S_t → S∞` (`Σ 1/p` converges), shares tend to `(u0_i + c_i S∞)/(N0 + C S∞)`. Endowments persist.
- `geometric_example`, `geometric_shares`: with `p_s = 2^s`, `S_t → 2`, so shares tend to `(u0_i + 2c_i)/(N0 + 2C)`.

Rising ownership prices protect existing owners from dilution by newcomers' contributions. Whether starting wealth washes out therefore depends on the price path as well as the distribution rule (455) and on how contributions are financed (458).

## Open
- Prices determined jointly with these contributions; here the price path is given.

Four tests: `slow_prices_wash_out_witness` applies `slow_prices_wash_out` (purchasing power `x t = t`, share tends to `1/2`) and `geometric_shares` (prices `2^s`, share tends to `5/8`) to initial units `(3,1)` and contributions `(1,1)`. `slow_prices_wash_out_NEGATIVE` keeps that model and drops the named hypothesis `hx` (`Tendsto x atTop atTop`) at `x = 0`: the share stays at `3/4`. Composition: the wash-out case is stage 455's limit, recovered when cumulative purchasing power diverges. Hollow: `1/2`, `5/8` and `3/4` are distinct computed limits/shares.
