# Stage 430: general end-to-end run

Status: PROVED

File: [`formal/EndToEndRun.lean`](../../formal/EndToEndRun.lean). Status: **proved** (7 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 9 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage430_witness_e2e_invariants_replay` applies `e2e_invariants` and `e2e_replay` to the shared model and gate at date `3`: shares sum to `1`, resources are positive, and replaying the record reproduces the state.
* NEGATIVE: `stage430_negative_drop_cert` drops `hc` (`Cert G t`) of `e2e_interface` in the same model with settlement removed: date `0` is uncertified and the run is held at the initial state instead of taking the market step.
* Hollow test: the witness conclusions are invariants and audit replay of the actual run, and the NEGATIVE distinguishes the held state from the market step by its reserve; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose the invariants/replay with `e2e_interface` loss accounting at a certified date in one statement for this model. Label unchanged: PROVED.
