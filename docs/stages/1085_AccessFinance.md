# Stage 1085: AccessFinance (access to assets and finance)

File: [`formal/AccessFinance.lean`](../../formal/AccessFinance.lean) (4 audited declarations; imports Mathlib, `IssuanceLevers`, `GrantKeepsEveryone`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `whole_unit_excludes` (NEGATIVE): with whole units only, wealth below the price buys nothing.
* `fractional_access`, `fractional_proportional`: fractional units give every positive wealth a positive holding, in proportion to what it put in.
* `pooled_access`: a pooled fund's shares sum to one.

**Built on.** Stages 904 (`floor_pos_904`), 933 (`floor_mono_933`, `floor_zero_933`).

Status: **PROVED**.

## Not claimed

Transaction costs, or credit for buying whole units.
