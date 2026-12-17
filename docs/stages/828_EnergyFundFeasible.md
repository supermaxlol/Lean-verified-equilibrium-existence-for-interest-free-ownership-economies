# Stage 828 — EnergyFundFeasible (the 817 capstone with every share feasible and the allocation constructed)

Status: PROVED

File: [`formal/EnergyFundFeasible.lean`](../../formal/EnergyFundFeasible.lean) (1 theorem; imports EnergyFundEquilibrium). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, 1 audited declaration using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx)

## Setting

The 817 statement takes an allocation `x` that is at least as good as every feasible allocation but does not require
`x` to be feasible; it shows `Q/M ≤ 1` but not `0 ≤ Q/M`; and it takes a retention `r ≥ δ̄/y` without `r ≤ 1`.

## Proved

- **`feasible_fund_equilibrium`.** With `0 ≤ δ̄ ≤ y`, `0 ≤ Q ≤ M`, nonnegative capacities and energy budget, there is
  an allocation `x` (from 815 `opt_exists`) that is feasible and value-maximising, and:
  - every member weakly prefers `x` to every feasible allocation (816);
  - the retention `r* = δ̄/y` lies in `[0, 1]`, capacity never falls below its start on any depreciation path below
    `δ̄`, and the payout is `(y − δ̄) K` (812);
  - the investor share `β* = Q/M` lies in `[0, 1]`, the investor receives `Q` in expectation and `M − Q ≥ 0` stays at
    home (813);
  - the investor's claim `β* R` never exceeds revenue `R` (807).

## Not claimed

- 817 is unchanged; this stage restates it with the feasibility conditions explicit.
- The energy project is not yet connected to the 818–823 fund constitution (contributions, claims, reserve).

## Batch H 600 to 899

feasible_witness_composition applies feasible_fund_equilibrium at one use and one member and exports the feasible optimal allocation and share legs. share_above_one_without_receipt_bound_NEGATIVE drops Q <= M in the same parameters.
