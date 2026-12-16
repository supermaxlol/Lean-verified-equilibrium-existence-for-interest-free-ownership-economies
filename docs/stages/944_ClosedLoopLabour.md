# Stage 944: ClosedLoopLabour (the closed loop with unequal labour)

Status: PROVED

File: [`formal/ClosedLoopLabour.lean`](../../formal/ClosedLoopLabour.lean) (2 audited declarations; imports Mathlib, `ClosedLoop`, `LabourIssuance`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stage 927 closed the loop with equal labour. This stage allows any positive labour weights `ℓ`
summing to one. Household `i` is paid the wage `ℓ i · (1 - α) A K^α`.

`closed_loop_labour` states, at the depreciation-adjusted stationary stock `K = K*_δ`:

* every household's plan is optimal under no borrowing, and the most patient holds the capital;
* the ownership path from those choices, under equal issuance and under labour-weighted issuance;
* under labour-weighted issuance a non-saver's share is `(1 - λ) γ ℓ i / (1 + γ)`, so it is
  proportional to its wage;
* consumption is output less replacement, `C = Y - δ K`;
* reinvestment rebuilds the stock, `(1 - δ) K + (Y - C) = K`.

Wages pay labour. Issuance only allocates ownership. The two stay separate: the labour weights
enter issuance only as weights.

## Not claimed

Labour is still given, not chosen. The statement is at the stationary state; the date-by-date accounting off it is Stage 943.
