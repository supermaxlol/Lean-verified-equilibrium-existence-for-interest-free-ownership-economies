# Full Formula Roadmap — Stages 1417–1466

Author: Shehzad Ahmed. Date: 2026-12-16.

## Framing

Stages 1417–1466 formalise the **full formula** S_{t+1} = T(S_t, Γ(S_t))
with viability S_0 ∈ V∞ = ⋂ₙ Vₙ, V_{n+1} = Vₙ ∩ Pre(Vₙ), across the
post-wage regime. The post-wage branch is a **shifted regime** inside
TEER (Theory of Endogenous Economic Reproduction), not a destination:
interest-free and post-wage economies are regimes/applications. The
later TEER roadmap (1467–1566) is unchanged by this branch; nothing here
reorders or replaces it.

Production, distribution and coordination are proved separately:
positive output at zero human labour does not imply household claims,
and household claims do not imply joint market/institutional clearing.

## Milestones (from ROADMAP_POSTWAGE_1417_1466.md)

- M21 1417–1421 Automation and the changing production function.
  Gate: production framework with labour not assumed indispensable;
  1421 zero-labour positive production conditions.
- M22 1422–1426 Autonomous capital formation and reproduction.
  Gate: 1426 self-reproducing autonomous capacity conditions.
- M23 1427–1431 Household income without employment.
  Gate: 1431 finite-horizon post-wage economy (first stopping point).
- M24 1432–1436 Ownership distribution and concentration.
  Gate: 1436 sufficient conditions for persistent broad ownership.
- M25 1437–1441 Aggregate demand and distributional closure.
  Gate: 1441 joint general equilibrium.
- M26 1442–1446 Transition wage→post-wage.
  Gate: 1445 infinite reproduction; 1446 dynamic capstone
  (primary mathematical objective).
- M27 1447–1451 Alternative institutional distribution systems.
  Gate: 1451 matched-assumption regime comparison; no regime assumed
  optimal.
- M28 1452–1456 ESC infrastructure for autonomous production.
  Gate: 1456 recognition→contracts→ownership→settlement equilibrium.
- M29 1457–1461 Stability, resilience, governance.
  Gate: 1461 governance stability + economic viability jointly.
- M30 1462–1466 General theory and independent validation.
  1462 identification (formal), 1463 simulation (not proof),
  1464 empirical validation (not proof), 1465 formal capstone,
  1466 release. Gate: theory assembled with negative results intact.

## Standing rules per stage

Named gap closed; earlier stages composed listed; at least one
NEGATIVE; non-vacuity witness (explicit instance, all hypotheses hold);
supplied-versus-derived table; honest PROVED/PARTIAL/OPEN label from
the Lean itself; hypothesis changes during fixes listed for release
notes. Drafts stay separate: no integration/publish before v2.32
gates pass.

## Ultimate-test criterion

The branch is only as good as its measurable ultimate test. Every
quantity below must be defined so it can, in principle, be measured
on a real or simulated system, with units and an observation procedure
stated before outcomes are seen:

- **S** — complete state vector with each component measurable
  (capital stocks, resources, energy/compute, ownership distribution,
  institutional/financial state); no hidden component invoked post hoc.
- **Γ** — decision architecture derived, not supplied: the mapping
  from state to actions/claims must be computable from stated rules.
- **T** — transition assembled from stated layers; one-step-ahead
  prediction error of S_{t+1} reported, not just existence.
- **V∞** — viability kernel membership testable: distance/buffer to
  the kernel boundary reported as a number, with the boundary
  computed from stated constraints.
- **Buffer** — buffer = distance to boundary; prediction: larger
  buffer ⇒ higher persistence under matched shocks.
- **Valuation** — claims valued by a stated rule; detachment =
  valuation minus reconciled underlying productive value, reported.
- **Reconciliation delay** — time between a productive event and its
  recognised/settled claim; prediction: longer delay ⇒ larger
  detachment and lower persistence, other things matched.

### Predictions (registered before outcomes)

1. **Persistence:** systems inside V∞ with larger buffer persist
   longer under matched shock processes than systems near/outside
   the boundary.
2. **Detachment:** detachment grows with reconciliation delay and
   with valuation rules disconnected from recognised events; audit/
   reconciliation shrinks it.
3. **Kernel enlargement:** upstream redesign of Γ/T (ownership
   breadth, contestability, audit, switchable upkeep) enlarges V∞
   or increases buffer for the same state, versus downstream-only
   adjustment.

### Baselines, falsifier, holdout

- **Simpler baseline:** every prediction is tested against a simpler
  competitor (e.g. buffer-only, delay-only, or standard
  income/concentration predictors) — the full architecture must beat
  it out of sample, not merely fit.
- **Preregistered falsifier:** if, on the registered holdout, buffer
  does not predict persistence, delay does not predict detachment,
  or redesign does not enlarge the kernel beyond the simpler
  baseline, the architecture claim is withdrawn to "sufficient design
  pattern" for that domain. Gate-blocked tests are reported not run
  and excluded from the multiplicity family.
- **Holdout discipline:** one evaluation on untouched holdout data,
  multiplicity control across the family actually run, negative/
  shuffled controls, no tuning after seeing holdout outcomes.
- **NEGATIVE preserved:** every stage NEGATIVE and every falsified
  prediction stays in the record; withdrawn claims (e.g. earlier
  memory/reflexive benefit) are not revived by this branch.

## Stopping points

1431 finite post-wage economy; 1446 dynamic infinitely reproducing
post-wage economy (primary); 1466 assembled theory with independent
evaluation. No stopping point is claimed closed before review plus
release.
