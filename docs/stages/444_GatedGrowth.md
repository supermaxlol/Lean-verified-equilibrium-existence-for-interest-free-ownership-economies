# Stage 444: evidence gating, record and audit replay inside the growing stochastic run


Restriction: authorization, signatures and settlement are supplied external facts. This stage proves gating and replay conditional on them.
Status: PROVED

File: [`formal/GatedGrowth.lean`](../../formal/GatedGrowth.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 7 clean audits).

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
