# Stage 438: the integrated theorem on one concrete accepted economy

Status: PROVED

File: [`formal/ConcreteIntegrated.lean`](../../formal/ConcreteIntegrated.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 4 clean audits).

## Setup
The economy is the accepted voluntary formation from stage 405:
- two CRRA households;
- equilibrium price 2, with 3 units bought by each household;
- a first-date loss of 8;
- the ongoing reserve and pool start at 0.

## Results
- `concrete_run`: the full stage-433 theorem holds on this economy for any shock path, any governance rule and any evidence pattern.
- `two_rules`: two alternative rules run on the same shock path start from the same formation ownership. Both keep every household's resources positive and shares summing to 1 at every date.
- `formation_shares`: the formation shares are (1/2, 1/2).
- `equal_holders_stay`: under the stage-435 share law, equal holders stay equal for every rule and every issuance path.

The realized first-cycle numbers for this economy, in the good and bad states, are in stage 405.

## Limit
The evidence predicates in stage 405 are set to `True`. This is a test fixture, not a claim about any real consent or settlement.
