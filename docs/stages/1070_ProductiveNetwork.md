# Stage 1070: ProductiveNetwork (a general productive network)

File: [`formal/ProductiveNetwork.lean`](../../formal/ProductiveNetwork.lean) (5 audited declarations; imports Mathlib, `StationaryOwnershipEquilibrium`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `fixed_nonpos`, `fixed_zero`: in a productive network, `d ≤ A d` forces `d ≤ 0`, and `d = A d` forces `d = 0`.
* `leontief_unique`, `network_output`: every non-negative final demand is served by exactly one gross output, and it is non-negative.
* `value_added_identity`: value added over gross output equals the value of final demand, at any prices.

**Built on.** Stage 876 (`leontief_876`, `prices_876`, `no_output_876`).

Status: **PROVED**.

## Not claimed

Substitution between inputs and choice of technique. Productivity is assumed.
