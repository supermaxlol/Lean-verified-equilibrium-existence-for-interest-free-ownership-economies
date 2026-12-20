# Stage 444: evidence gating, record and audit replay inside the growing stochastic run


Restriction: authorization, signatures and settlement are supplied external facts. This stage proves gating and replay conditional on them.
Status: PROVED

File: [`formal/GatedGrowth.lean`](../../formal/GatedGrowth.lean). Status: **proved** (7 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 9 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Setup
Each date of the stage-443 run (market step plus issuance) now executes only when the stage-428 gate certifies it. Certification needs:
- a quorum of authorized attesters signing each enterprise's reported loss and output;
- settlement evidence for the date.

Otherwise the state is held unchanged. Authorization, signatures and settlement are external facts supplied by an adapter.

## Proved on every shock path and evidence pattern
- **Provenance:** every change of state was certified.
- **Every date:** shares sum to 1 and resources are positive.
- **Certified dates:**
  - the 409 equilibrium holds;
  - losses are absorbed exactly;
  - the next state is the stage-443 transition, following the 435 share law.
- **Record and audit:** the record is append-only. Replaying it from the initial state reproduces the current state.
- **Non-anticipation:** the state at `t` depends only on shocks before `t`.
- **Truth:** if fewer than `k` authorized attesters are dishonest, the certified loss figures are true.

Without the honest-quorum condition, stage 428 `certified_not_true` applies: the software checks evidence, it does not establish what happened. Claim-level disputes and arbitration are stage 413 (and 418 for arbiter incentives). They are not wired into this run.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage444_witness_g_invariants_replay` applies `g_invariants` and `g_replay` to the shared model, gate and constant good path: date-`2` shares/resources invariants hold and replay reproduces the state.
* NEGATIVE: `stage444_negative_drop_cert` drops `hc` (`Cert G t`) of `g_certified` in the same model with settlement removed: the growing run is held at the initial state with units still `6`.
* Hollow test: the witness conclusions are invariants and audit replay of the gated growing run, and the NEGATIVE is a held transition; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose invariants/replay with `g_truth`, so truth of the loss figures used at a certified date is not proved in the same statement. Label unchanged: PROVED.
