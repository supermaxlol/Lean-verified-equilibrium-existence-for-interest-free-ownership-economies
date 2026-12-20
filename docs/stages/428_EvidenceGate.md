# Stage 428: evidence gating, persistent record and audit replay


Restriction: evidence, authorization and settlement flags are supplied external facts. Truth of certified figures is not proved here.
Status: PROVED

File: [`formal/EvidenceGate.lean`](../../formal/EvidenceGate.lean). Status: **proved** (9 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 11 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Setup
Stage 409 runs the canonical state on supplied `Inputs` (reported losses, output, reserves).
Here each date carries external evidence (`Gate`): who is authorized (`auth`), a quorum size
`k`, the signer sets on each enterprise's loss and output figure, and a settlement flag.
`gatedRun` executes the stage-409 `step` on a date only if the date is certified (`Cert`:
quorum on every loss, quorum on every output, settlement present); otherwise the state is held.

## Results
- `gated_executed_certified`: any change of state was certified (provenance).
- `gated_step`, `gated_interface`: a certified date is a stage-409 date equilibrium with
  ownership carried forward and exact loss accounting.
- `gated_shares`, `gated_resources_pos`: in every state (executed or held) shares sum to 1 and
  resources are positive.
- `log_prefix`: the record of executed transitions (date, inputs) is append-only; the record
  at `t` is a prefix of the record at every later date.
- `replay_log`: an independent auditor holding only the initial state and the record
  recomputes the current state exactly.
- `quorum_truth`: if honest attesters sign only true figures and at most `f < k` authorized
  attesters are dishonest, every certified figure equals the true figure.
- `certified_not_true`: without that hypothesis certification does not imply truth (one
  dishonest authorized signer, quorum 1, certifies 1 when the truth is 0).

## What this does not establish
The software checks evidence; it does not establish what happened in the world. Not proved:
correctness of the authentication adapter, that `f < k` holds for any real set of attesters,
signature cryptography, or physical asset existence. Disputes over certified figures are
stage 413; arbiter incentives are stage 418.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_quorum_truth` applies `quorum_truth` with two attesters, quorum `k = 2`, `f = 0`, reported and true figures `![7,11]`: the certified figure for enterprise `1` equals the truth `11`. The shared gate definition in this file is reused downstream.
* NEGATIVE: `quorum_truth_NEGATIVE` drops `hfk` (`f < k`) in the same two-attester model: with both attesters dishonest the quorum is met while reported `11` differs from truth `7`.
* Hollow test: the witness conclusion is truth of a certified figure under the honest-quorum bound, and the NEGATIVE is a certified false figure; neither restates the quorum hypothesis.
* Composition: OPEN. The witness does not compose `quorum_truth` with `gated_interface` so that the figures used in a certified gated transition of the shared model are proved true in one statement. Label unchanged: PROVED.
