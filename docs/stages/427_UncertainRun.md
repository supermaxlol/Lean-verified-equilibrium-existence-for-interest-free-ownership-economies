# Stage 427: uncertain outcomes and state-dependent governance in the canonical run

Status: PROVED

File: [`formal/UncertainRun.lean`](../../formal/UncertainRun.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits).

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
