# Stage 924: OnlyTopHolds (only the most patient hold capital)

Status: NEGATIVE

File: [`formal/OnlyTopHolds.lean`](../../formal/OnlyTopHolds.lean) (5 audited declarations; imports Mathlib, `StationaryHolder`). Status: **compiled** for the original declarations (0 errors, 0 warnings, standard axioms only, no sorryAx); the backfill witness and NEGATIVE below are added but not yet compiled.

Stage 908 showed that the most patient household holding all capital is a stationary state.
Here the converse: in any stationary state where every plan passes Stage 907's test, a household
that is strictly less patient than `1 / R` holds no capital.

* `impatient_saves_nothing`: let a plan `b` pass the test (Euler inequality everywhere, equality
  where it saves). If consumption is the same at `t` and `t + 1` and `β R < 1`, then `b t = 0`.
* `holders_are_top`: in a stationary allocation where each household's plan passes the test with
  constant consumption, every household with positive holdings has `β_i R = 1`.
* `several_savers_tied`: two households holding capital in such a state have the same patience.

So several savers can coexist in a stationary state only when they tie at the top (Stage 919).

Backfill (not yet compiled): `witness_holders_are_top` applies `holders_are_top` at one household with `β = 1 / 2`, `R = 2`, `W0 = 3`, constant grant and holdings `1`; `impatient_saves_nothing_NEGATIVE` drops the named hypothesis `hlt` (`β R < 1`) in the same model, where every other hypothesis of `impatient_saves_nothing` holds but holdings are `1`, not `0`.

## Not claimed

States that are not stationary, and convergence to a stationary state.
