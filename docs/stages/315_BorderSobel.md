# Stage 315: The Border–Sobel optimal audit schedule

Status: PROVED

Lean 4.35 + Mathlib. 13 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.
File: `formal/BorderSobel.lean`.

## Setting
Finite states `S`. Output `y`, repayment schedule `R ≤ y`. Reporting `m` triggers an audit with probability `a m`.
A detected lie forfeits all output (the maximal penalty, as in Border–Sobel 1987 and stage 308).
Truth-telling: `IC y R a :  ∀ s m, (1 − a m)(y s − R m) ≤ y s − R s`.

Define `g s m = (R s − R m)/(y s − R m)` when `R m < R s`, else `0`, and `astar m = max_s g s m`.

## Results
* `ic_iff`: an audit schedule with values in [0,1] is IC **iff** `astar ≤ a` pointwise.
* `astar_ic`: `astar` is itself IC, so it is the least IC schedule.
* `cost_min`: `astar` minimizes expected audit cost `Σ π m · c · a m` over all IC schedules.
* `top_no_audit`: the report with the highest repayment is never audited.
* `astar_antitone`: lower reported repayments are audited more (Border–Sobel monotonicity).
* `astar_lt_one`: if `R < y`, no report is audited with certainty. Random audits strictly beat
  deterministic (Townsend/Gale–Hellwig) verification.
* Helpers: `g_nonneg`, `g_le_one`, `pair_iff`, `astar_nonneg`, `astar_le_one`.

## Honest limits
The audit schedule is optimal **for a given repayment schedule `R`**. The joint optimization over `R`
under the lender's break-even constraint (the full Border–Sobel program, including their result that
the optimal `R` is weakly increasing) is **not** proved. Commitment to audit and a collectable maximal
penalty are assumed. With a bounded penalty, see stage 313.

## Witness and NEGATIVE (four tests)
- `astar_lt_one_witness`: outputs `2`/`4`, repayments `1`/`2`, strict residual in both states. The headline is applied at report `0`.
- `astar_lt_one_NEGATIVE_without_hR`: repayments `1`/`4` drop `hR` (full surrender in the high state); the audit need at report `0` is `1`, so `astar` is not below `1`.
- OPEN: `ic_iff`/`cost_min` still have no named witness/NEGATIVE pair, and the joint optimisation over `R` remains unproved as stated in the limits.
