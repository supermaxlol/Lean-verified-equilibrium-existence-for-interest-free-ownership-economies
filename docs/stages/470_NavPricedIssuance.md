# Stage 470: issue prices set jointly with contributions (value-per-unit pricing)

Status: PROVED

File: [`formal/NavPricedIssuance.lean`](../../formal/NavPricedIssuance.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits, no sorryAx).

## Setup
In stage 459 the issue-price path `p_s` was given from outside. Here the price is set inside the model as value per unit, `p_t = V_t / N_t`. At each date, contributions `C = Σ c_i` buy `C / p_t` new units at that price and add `C` to firm value. Existing value grows by a factor `q ≥ 1`:
`V_{t+1} = q V_t + C`, `N_{t+1} = N_t + C · N_t / V_t`.

## Results
- `N_eq_S`: `N_t = N0 + C · S_t` with `S_t = Σ_{s<t} 1/p_s`. The stage-459 share formulas therefore apply to this endogenous price path.
- `V_ge`, `V_pos`, `N_pos`: `V_t ≥ q^t V0 > 0` and `N_t > 0`.
- `N_le`, `sumCV_le`, `inv_p_le`: when `q > 1`, the unit count stays bounded and `Σ 1/p_s` is finite.
- `S_converges`: when `q > 1`, `S_t → L` for some finite `L ≥ 0`.
- `nav_constant_price`: when `q = 1`, the price stays at `V0/N0` at every date.
- `nav_wash_out`: when `q = 1`, shares converge to `c_i / C`, so initial endowments wash out.
- `nav_persist`: when `q > 1`, shares converge to `(u0_i + L c_i)/(N0 + L C)`, so initial endowments persist.

## Reading
Under value-per-unit pricing, the long-run weight of initial owners is decided by whether existing value grows on its own (`q > 1`) or grows only through new contributions (`q = 1`).

## Open
- The exact value of `L`.
- Prices set by a market-clearing condition other than value per unit.
- Strategic choice of contributions when households take the price into account.

Four tests: `nav_persist_witness` applies `nav_persist` at `q=2` and `nav_wash_out` at `q=1` to initial units `(3,1)`, contributions `(1,1)`, `V0=4`. `nav_persist_NEGATIVE` keeps that model and drops the named hypothesis `hq` (`1 < q`) at `q=1`: no finite `L` gives the persistent formula, since the share tends to `1/2 ≠ (3+L)/(4+2L)`. Composition: both conclusions route through stage 459's `slow_prices_wash_out`/`fast_prices_persist` via `N_eq_S`. Hollow: the two limits are distinguished by the computed equation `(3+L)/(4+2L) ≠ 1/2`.
