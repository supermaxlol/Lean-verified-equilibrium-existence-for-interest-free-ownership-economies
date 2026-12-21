# Stage 944: ClosedLoopLabour (the closed loop with unequal labour)

Status: PROVED

File: [`formal/ClosedLoopLabour.lean`](../../formal/ClosedLoopLabour.lean) (4 audited declarations; imports Mathlib, `ClosedLoop`, `LabourIssuance`). This backfill edit was not compiled and no CI verdict for it is in evidence; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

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

## Backfill witness and NEGATIVE

- Check-first: no witness/NEGATIVE was in file. Added `closed_loop_labour_witness`, applying `closed_loop_labour` by name at `α = 1/2`, `A = 1`, `δ = 0`, `γ = 1`, `lam = 0`, two households with `β = ℓ = s0 = fun _ => 1/2`, holder `0` (goods-resources component of the headline).
- Added `closed_loop_labour_NEGATIVE`, dropping the single named hypothesis `hsum` (`∑ i, ℓ i = 1`) in the same model with `ℓ = fun _ => 1`; total income then exceeds output less replacement by the positive wage, so that component, and hence the full headline conclusion, fails.
- Audited count 2 → 4, with qualified `#print axioms` lines for both new declarations. No existing statement was changed or weakened.
- Label mismatch flagged: the formal header states no PROVED/PARTIAL label, while this note keeps PROVED; the label is not upgraded. Not compiled in this evidence; no CI verdict.
