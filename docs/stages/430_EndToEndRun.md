# Stage 430: general end-to-end run

Status: PROVED

File: [`formal/EndToEndRun.lean`](../../formal/EndToEndRun.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits).

## Setup
`e2eRun` runs the canonical state (409). It uses:
- any finite set of households (nonempty) and of enterprises;
- a shock path `ω`;
- a governance rule `P : State → shock → Inputs` that chooses each date's reserves, pool and
  distributions from the current state;
- evidence `G` (428): a date executes only if it is certified, otherwise the state is held.

Stage 423 is one fixed numerical instance; this stage fixes nothing.

## Results
- `e2e_eq_gated`: the run equals the 428 gated run with the inputs the rule chose.
- `e2e_interface`: at every certified date it satisfies:
  - date equilibrium;
  - ownership carried forward;
  - exact loss absorption by reserve, protection pool, owners (limited) and write-off.
- `e2e_invariants`: at every date shares sum to 1 and every household's resources are positive.
- `e2e_provenance`: every change of state was certified.
- `e2e_log_prefix`, `e2e_replay`: the record is append-only, and replaying it reproduces the state.
- `e2e_nonanticipating`: the date-`t` state uses only shocks before `t`.

## Not proved
- Which governance rule is better for welfare.
- The probability law of the shocks.
- That the evidence reflects the world, beyond the 428 honest-quorum condition.
