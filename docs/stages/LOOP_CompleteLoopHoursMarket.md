# The labour market of one date, at any capital, capacity and wage levy

Module: `CompleteLoopHoursMarket.lean`. Label: **PROVED** for one date at given inputs. Author: Shehzad Ahmed.

`CompleteLoopHours` clears the labour market at a constant wage levy and a constant compute capacity.
Votes change both from date to date. This file states the market of a single date with three inputs:
capital `K`, compute capacity `C` and the wage levy rate `τ`, a share of output. Labour, output, compute
rent, the net wage and each household's hours are functions of `(K, C, τ)`.

| Result | Content |
| --- | --- |
| `market_clears` | At every `K > 0`, `C > 0` and `0 ≤ τ < 1 - α - γ`: each household's hours are its one best choice; labour clears at one positive level only; output uses that labour and the compute that fits capacity; the net wage is labour's marginal product less the levy; rent is that of the cleared compute market and is positive exactly when capacity binds; net pay is `(1-α-γ-τ) Y`; the levy raises `τ Y`; capital income, net pay, the levy, compute and rent use up output. |
| `YM_eq_outC`, `rentM_eq_rent` | Output and rent are the votes' `outC` and the cleared market's `rent` at the labour households choose. |
| `split_room` | In the votes the wage levy is `(1 - s) λ` for a split `s`. The votes' standing conditions give the room this market needs. |
| `NM_contOn`, `YM_contOn`, `rentM_contOn`, `wM_contOn`, `hM_contOn`, `netPay_contOn`, `workCost_contOn` | Labour, output, rent, the net wage, hours, net pay and the cost of work are jointly continuous in `(K, C, τ)`. |
| `levy_moves_hours` | A higher rate lowers that date's labour, output and every worker's hours, and never raises rent. |
| `dated_levy_moves_its_date` | With the same capital and capacity, raising the rate at one date lowers hours at that date and leaves every other date as it was. |
| `capacity_mono` | More capacity never lowers labour or output. |
| `market_witness` | One economy at capital one. Capacity `16`, rate `1/8`: labour `1`, output `12`, no rent. Capacity `1/128`, rate `1/8`: capacity binds, labour `1/4`, output `3/4`, rent `21/64`. Capacity `16`, rate `15/64`: labour `1/4`, output `6`. |
| `one_rate_for_all_dates_NEGATIVE` | Drop the date's own rate: hours chosen at one rate are strictly worse than the date's own at another rate, for every household that can work. |

Limits:
- This is one date. Capital, capacity and the levy rate are given. The dated household side is
  `CompleteLoopVoteHouseholds`, and nothing here joins the two.
- Wealth does not change hours.
- Continuity is on `τ < 1 - α - γ`. At the bound itself nobody works
  (`CompleteLoopHours.full_wage_levy_NEGATIVE`).

Base used: `CompleteLoopHours` (`outR_atL`, `branch_min`, `labour_clears_iff`, `wage_levy_lowers`) and
`CompleteLoopVoteEconomy` (`atCap`, `outC`, `rentC`).
