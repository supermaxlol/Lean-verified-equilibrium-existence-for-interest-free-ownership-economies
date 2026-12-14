# Stage 409: one canonical state with verified interfaces

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits `[propext, Classical.choice, Quot.sound]`). Source: [`formal/CanonicalState.lean`](../../formal/CanonicalState.lean).

## What is proved
* `State` holds household resources, ownership, enterprise reserves and the protection pool. The invariants are inside the type: resources > 0, ownership ≥ 0, ownership clears supply, reserves and pool ≥ 0.
* `Inputs` is the evidence boundary: preferences, income, reported losses, output, next reserves and pool resources.
* `step` is the one transition. Its proved interfaces:
  * the market is in equilibrium at the state;
  * holdings become the next date's ownership;
  * next resources are income plus the limited-liability net distribution;
  * reserve + pool + owners + write-off = reported loss, exactly;
  * ownership shares are a distribution.
* `run_interface` gives all of these at every date.
* `ofFormation` and `formation_run` start the same state type from an accepted voluntary formation.
## Limits
`Inputs` are not proved true in the world. The selected equilibrium is not unique.
