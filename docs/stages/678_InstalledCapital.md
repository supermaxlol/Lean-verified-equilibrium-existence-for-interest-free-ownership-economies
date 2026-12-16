# Stage 678: installed capital carried across periods

Status: PROVED

File: [`formal/InstalledCapital.lean`](../../formal/InstalledCapital.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

**Setting.**
- State: savings S_h > 0 and installed holdings H_hj ≥ 0. Installed capacity is X_j = Σ_h H_hj.
- The date's technology is E(X), any family of 491 economies. Scale, capacity, start-up cost, payoffs and beliefs may all depend on installed capital.
- The 490 equilibrium of E(X) jointly fixes new financing, capacity, prices and ownership.
- Income = 491 income + output of installed units paid to their owners. Pooling and saving work as in 491.
- Depreciation: H' = (1−d)(H + new units).

**Results.**
- **(i) `lstep_exists`, `lstep_pos`:** a next state exists, with savings positive and holdings nonnegative.
- **(ii) `lstep_unique`:** the next state does not depend on which equilibrium is selected (under `hinj`, as in 507).
- **(iii) `lpath_exists_unique`:** exactly one path for every shock sequence.
- **(iv) Accounts:**
  - `capacity_law`: X' = (1−d)(X + new capacity);
  - `new_capacity`: new capacity equals the equilibrium supply;
  - `installed_output`: owners receive exactly the output of installed capacity.

**Not claimed:**
- A resale market for installed units.
- Households foreseeing how capital changes technology (684).
- Effort, control, failure and disputes inside the loop (679–683).
- A lower bound keeping the economy alive (685).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 691, 700, 701: installed votes; outside claims; resale.
- Nothing in this note stays OPEN.
