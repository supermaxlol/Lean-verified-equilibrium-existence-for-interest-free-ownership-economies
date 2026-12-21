# Stage 438: the integrated theorem on one concrete accepted economy

Status: PROVED

File: [`formal/ConcreteIntegrated.lean`](../../formal/ConcreteIntegrated.lean). Status: **proved** (4 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 6 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage438_witness_concrete_run` applies `concrete_run` in formation state `0` with the shared gate and constant rule/path: first-date accounting is exact and shares/resources invariants hold at every date.
* NEGATIVE: `stage438_negative_drop_gamma_nonneg` drops `hγ` (`γ t ≥ 0`) of `equal_holders_stay`: issuance rate `γ = -1` moves the equal share `1/2` to `0` after one date.
* Hollow test: the witness conclusions are exact accounting and run invariants, and the NEGATIVE is movement of an equal share; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose the concrete run with the two-rule comparison `two_rules` and equal-holder path in one statement, and the evidence fixture does not establish real consent or settlement. Label unchanged: PROVED.
