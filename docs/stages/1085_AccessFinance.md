# Stage 1085: AccessFinance (access to assets and finance)

File: [`formal/AccessFinance.lean`](../../formal/AccessFinance.lean) (7 audited declarations; imports Mathlib, `IssuanceLevers`, `GrantKeepsEveryone`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `whole_unit_excludes` (NEGATIVE): with whole units only, wealth below the price buys nothing.
* `fractional_access`, `fractional_proportional`: fractional units give every positive wealth a positive holding, in proportion to what it put in.
* `pooled_access`: a pooled fund's shares sum to one.

* `fractional_floor_composition`: `fractional_access` composed with Stage 933's `floor_mono_933`, applied in the proof; witness at `P = 4`, `m = 1`, `n = 2`, `lam = 1/2`; NEGATIVE drops `lam < 1` (`lam = 2`) and floor monotonicity fails. `floor_pos_904` and `floor_zero_933` remain aliases not used in proofs.

**Built on.** Stages 904 (`floor_pos_904`), 933 (`floor_mono_933`, `floor_zero_933`).

Status: **PROVED**.

## Not claimed

Transaction costs, or credit for buying whole units.
