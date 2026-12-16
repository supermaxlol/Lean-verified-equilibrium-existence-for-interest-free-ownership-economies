# Stage 938: SavingRate (the saving rate and the consumption share)

Status: PROVED

File: [`formal/SavingRate.lean`](../../formal/SavingRate.lean) (2 audited declarations; imports Mathlib, `CapitalOutput`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

In the stationary state of Stages 922 and 923 the economy invests `δ K` each date to replace wear
and consumes the rest of output.

* `consumption_share`: consumption is the fraction `1 - δ α β / (1 - β (1 - δ))` of output.
* `saving_rate_below_alpha`: the investment rate `δ α β / (1 - β (1 - δ))` is strictly below the
  capital share `α` (for `β < 1`).

So the economy reinvests less than capital earns. The rest of capital income is consumed by the
holder, which is what Stage 928 found.

## Not claimed

Saving rates along paths away from the stationary state.
