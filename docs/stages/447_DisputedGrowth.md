# Stage 447: claims and disputes wired into the growing stochastic run

Status: PARTIAL

File: [`formal/DisputedGrowth.lean`](../../formal/DisputedGrowth.lean). Status: **compiled** (full compile: 0 errors, 0 warnings, 3 clean audits).

## Setup
- Enterprises are `Fin n`.
- Each date `t` has a stage-413 claims record `D t`. It holds:
  - the claim amounts and the pool funds `f0`;
  - the external predicates `attests` (independent auditor) and `upholds` (arbiter);
  - a final claims state reachable from the initial one under the 413 rules.
- A date executes only when both of these hold:
  1. the stage-428 gate certifies it;
  2. `ClaimsOK`: every claim is closed (paid or rejected, with no dispute open), and the protection payout the run uses for each enterprise equals what the claims process paid it.
- Otherwise the state is held.

## Results (every shock path, evidence pattern and claims record)
- `d_provenance`: every change of state had certified evidence and closed, matching claims.
- `d_invariants`: at every date, shares sum to 1 and resources are positive.
- `d_executed`: at an executed date:
  - the 409 equilibrium holds;
  - losses are absorbed exactly;
  - the next state is the stage-443 transition;
  - every nonzero protection payout went to a claim the auditor attested;
  - if that claim was disputed, the arbiter upheld it;
  - total payout is at most the pool funds.

## Limits
- The auditor's and arbiter's judgments are external facts. The model requires them; it does not make them true.
- The claims record must be supplied for each date. Its link to the real loss event is the evidence gate's job (stage 428).
