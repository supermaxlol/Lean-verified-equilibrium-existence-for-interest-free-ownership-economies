# Stage 828 — EnergyFundFeasible (the 817 capstone with every share feasible and the allocation constructed)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/EnergyFundFeasible.lean`](../../formal/EnergyFundFeasible.lean) (3 theorems; imports EnergyFundEquilibrium). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations, but their audit output is not in evidence.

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

Witness and NEGATIVE were already present in the formal file, so no formal change was made in this round. `feasible_witness_composition` applies `feasible_fund_equilibrium` by name at one use and one member (`y = 2`, `δb = 1`, `K0 = 1`, `Q = 1`, `M = 2`, `ρ = 1 / 2`, `E = 1`) and exports the feasible optimal allocation and share legs. `share_above_one_without_receipt_bound_NEGATIVE` drops the named hypothesis `hQM` (`Q ≤ M`) in the same parameters (`Q = 3`, `M = 2`, share `3 / 2 > 1`).
