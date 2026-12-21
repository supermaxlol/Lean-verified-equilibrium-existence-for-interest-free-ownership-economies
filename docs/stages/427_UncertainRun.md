# Stage 427: uncertain outcomes and state-dependent governance in the canonical run

Status: PROVED

File: [`formal/UncertainRun.lean`](../../formal/UncertainRun.lean). Status: **proved** (7 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 9 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Results
- `every_path`: for any scenario (inputs depending on the outcome path ω), the full stage-409
  interface holds on every path and at every date:
  - date equilibrium;
  - ownership and resources carried forward;
  - exact loss accounting;
  - shares summing to 1;
  - positive resources.
- `run_congr`, `path_nonanticipating`: the state at date t depends only on inputs before t,
  so the model does not use future information.
- `expected_accounting`: for any weights on finitely many paths, expected reserve use + pool
  payout + owners' loss + write-off = expected reported loss, per enterprise.
- Governance rules that depend on the state, e.g. next reserves or pool set from today's state:
  - `closedRun` is the closed-loop run under such a rule;
  - `closed_eq_run`: it equals the stage-409 run on the inputs the rule chose;
  - `closed_interface`: every invariant holds under any such rule;
  - `closed_nonanticipating`: the same shocks before t give the same date-t state.

## Not claimed
- Which governance rule is best (welfare).
- The shock distribution.
- That reported inputs are true. They cross the evidence boundary (stage 409 `Inputs`).

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage427_witness_every_path` applies `every_path` to the shared concrete model (two households, `6` units, resources `![10,12]`, holdings `![3,3]`) on the loss-`14` path at date `2`: shares sum to `1` and resources are positive. The shared state/inputs definitions in this file are reused by stages 428-449.
* NEGATIVE: `stage427_negative_drop_path_agreement` drops `h` (paths agree before `t`) of `path_nonanticipating` in the same model: date-`0` next reserves `5` versus `7` give different date-`1` states.
* Hollow test: the witness conclusion is the share/resource invariant of the actual path state, and the NEGATIVE distinguishes two states by their reserves; neither is a supplied field.
* Composition: OPEN. The witness does not compose `every_path` with `expected_accounting` over the two paths into one expected-accounting statement for this model, and the NEGATIVE does not show agreement before `t` is necessary for every component of the state. Label unchanged: PROVED.
