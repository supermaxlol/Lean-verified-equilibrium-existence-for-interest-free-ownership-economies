# Stage 433: the integrated economy in one environment

Status: **PARTIAL**. Bundle of supplied parts. Formation equilibrium is supplied, shock path, governance rule and evidence pattern are supplied. No new equilibrium existence is proved here. Witness and same-model NEGATIVE are drafted below pending CI; cross-stage composition beyond the imported bundle remains OPEN for this stage.

File: [`formal/IntegratedEconomy.lean`](../../formal/IntegratedEconomy.lean). Status: **proved** (1 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 3 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Results
- The file imports all 34 stage modules 399–432 together. They compile in one Lean environment and
  share the stage-409 canonical state.
- `integrated_economy`: start from an accepted voluntary CRRA formation equilibrium and run it under
  any shock path, any state-dependent governance rule and any evidence pattern. Then:
  1. first-date loss accounting is exact;
  2. date-0 ownership equals the formation holdings;
  3. at every certified date:
     - household optimality and market clearing hold;
     - ownership is carried forward;
     - losses are absorbed exactly: reserve → protection pool → owners (limited liability) → write-off;
  4. at every date, ownership shares form a distribution and every household's resources are positive;
  5. every change of state was certified, and replaying the record reproduces the state;
  6. there is no use of future shocks.

## Supplied, not proved
- The governance rule, the shock path and the evidence.
- That certified figures are true. This holds only under the 428 honest-quorum condition.
- Legal, Shariah or social legitimacy.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage433_witness_integrated` applies `integrated_economy` to the stage-405 formation (price `2`, holdings `3` each, loss `8`) with the shared gate and constant rule/path: first-date accounting is exact and shares/resources invariants hold at every date.
* NEGATIVE: `stage433_negative_drop_formation_equilibrium` drops `he` (formation equilibrium/clearing) in the same formation model: holdings `4` each against supply `6` give shares summing to `4/3`, not `1`.
* Hollow test: the witness conclusions are exact first-date accounting and run invariants, and the NEGATIVE is a share sum different from `1`; neither is a supplied field.
* Composition: OPEN. Formation equilibrium, governance rule, shock path and evidence are supplied; composition beyond the imported bundle, and any legitimacy claim, remain open. Label unchanged: PARTIAL.
