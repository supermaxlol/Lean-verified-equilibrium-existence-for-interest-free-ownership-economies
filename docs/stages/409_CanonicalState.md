# Stage 409: one canonical state with verified interfaces

Status: PROVED

Lean 4.35 + Mathlib. Status: **proved** (full compile: 0 errors, 0 warnings, 7 declarations with qualified `#print axioms` lines (5 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)). Source: [`formal/CanonicalState.lean`](../../formal/CanonicalState.lean).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_run_interface` applies `run_interface` to an explicit initial state (resources `3`, ownership `1`, reserve `1`, pool `1`, supply `2`) and explicit inputs at every date (unit data, income `1`, loss `3`, output `2`, next reserve/pool `1`), giving equilibrium, transitions, accounting, shares and positivity at every date.
* NEGATIVE: `shares_distribution_NEGATIVE` drops `hN : ∀ j, 0 < N j` at supply `0` with ownership `0` (same resources/reserve/pool): every share is `0/0 = 0`, summing to `0 ≠ 1`. Inside `run`, `hN` is a proof argument and cannot be dropped there; the share interface is where positivity is essential.
* Composition: The witness composes the canonical `step`/`run` interfaces (stages 400–402, 406) on concrete state and inputs.
* Hollow test: Market outcomes and transitions are derived; `Inputs` remain the supplied evidence boundary. Label unchanged: PROVED.
