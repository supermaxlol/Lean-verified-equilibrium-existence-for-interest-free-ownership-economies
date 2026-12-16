# Post-wage comparative simulation (Stage 1463)

Roadmap 1417--1466, Milestone 30 (1462--1466), Stage 1463:
`PostWageComparativeSimulation`.

**Label: SIMULATION DESIGN -- NOT A PROOF, NOT YET RUN.** Nothing in
this note is a Lean theorem, a simulation result, or evidence about a
real economy. No simulation has been executed for this stage in this
draft; the numbers below are design parameters and pre-stated
predictions, not outcomes. Simulation results, when produced, are
labelled simulation and never upgraded to proof.

## Purpose

Compare the Milestone 27 regimes -- concentrated private (1447),
universal (1448), public trust (1449), mixed (1450) -- under matched
production, technology and resource assumptions, through the
transition and under the Milestone 28--29 settlement, governance and
viability conditions, so the formal comparison of Stage 1451 is
tested dynamically rather than only at stated numbers.

## Design (to be implemented, not yet implemented)

- **State:** autonomous and conventional capital, resources, energy
  and compute inputs, ownership distribution, institutional state --
  the roadmap state `S_t`, at household level with stated
  heterogeneity in initial ownership, needs and saving behaviour.
- **Regimes:** the four Milestone 27 regimes at matched initial
  surplus paths, plus stated variants (ownership cap, equal issuance
  rate, public deductions and leakage, mixed sector shares).
- **Shocks:** common production shock, sector-specific shock,
  recognition-error shock, governance-capture attempt; each at
  pre-stated sizes and frequencies, with fixed published seeds.
- **Metrics, pre-stated:** share of households below the floor,
  minimum and median household income, concentration index, capital
  path against maintenance requirement, settlement shortfall,
  uncorrected recognition errors, recovery time after shock.
- **Predictions registered before running:** universal and mixed
  regimes hold the floor at lower surplus than concentrated;
  public-regime ranking reverses as deductions rise (Stage 1451);
  common shocks erase mixed-regime diversification (Stage 1450);
  maintenance-starved distribution raises current income and lowers
  later capital (Stage 1459). Each prediction states the metric,
  direction and threshold that would count as failure.
- **Ablations:** remove the ownership floor, the governance cap, the
  maintenance reserve and exact recognition one at a time; the
  architecture claim survives only if each removal worsens its
  pre-stated metric.
- **Reporting:** code, seeds, parameter files and full metric tables
  published with the run; failed predictions reported as failed, in
  the same table as passes.

## Honest status

**Status: PARTIAL -- design only.** Not implemented, not run, no
results claimed. A completed simulation would still not be a proof
of the formal claims (Stages 1447--1462, 1465) nor empirical evidence
(Stage 1464); it would show what the stated mechanisms do at stated
parameters, including where they fail.

**Not claimed.** No simulation result, no forecast, no number about a
real economy, and no validation of the theory.
