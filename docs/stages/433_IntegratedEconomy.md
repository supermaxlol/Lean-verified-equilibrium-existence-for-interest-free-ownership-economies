# Stage 433: the integrated economy in one environment

Status: **PARTIAL**. Bundle of supplied parts. Formation equilibrium is supplied, shock path, governance rule and evidence pattern are supplied. No new equilibrium existence is proved here. Witness, same-model NEGATIVE and cross-stage composition beyond the imported bundle remain OPEN for this stage.

File: [`formal/IntegratedEconomy.lean`](../../formal/IntegratedEconomy.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 1 clean audit).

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
