# Stage 1419 — EndogenousAutomationChoice

# Endogenous automation choice (Stage 1419)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1419: derive
firms' automation decisions from costs, productivity and constraints.
Stage 1418 classified tasks by supplied costs; this stage derives the
automated fraction itself as a cost-minimising choice, so automation
is an outcome of relative prices, not an assumption.

The restricted layer is one firm choosing an automated fraction `a`
to minimise unit cost `(1 - a) * wL + a * cM + (k / 2) * a ^ 2`,
where `wL` is the human labour cost per unit, `cM` the machine cost
per unit and `k > 0` a convex adjustment, integration and oversight
cost. The quadratic term is what makes the choice interior rather
than bang-bang. The optimum, its threshold form and its comparative
statics are derived exactly, by completing the square: cost above the
optimum is `(k / 2) * (a - aStar) ^ 2`, with no approximation.

**Results.**

* `cost_gap`: for every `a`, unit cost exceeds cost at
  `aStar = (wL - cM) / k` by exactly `(k / 2) * (a - aStar) ^ 2`.
* `aStar_minimises`: `aStar` is the unique global cost minimiser.
* `aStar_nonpos_iff`: the unconstrained optimum is non-positive
  exactly when machine cost is at least human labour cost; then the
  constrained optimum on `[0, 1]` is the corner `a = 0`
  (`corner_zero_optimal`).
* `aStar_ge_one_iff`: the optimum reaches full automation exactly
  when the cost saving `wL - cM` is at least the adjustment scale
  `k`; then `a = 1` beats every smaller fraction in `[0, 1]`
  (`corner_one_optimal`).
* `aStar_mono_wage`, `aStar_anti_machineCost`: dearer human labour
  raises chosen automation; dearer machines lower it.
* `no_automation_when_machine_dearer` (NEGATIVE): when `cM ≥ wL`,
  every positive automated fraction costs strictly more than none.
  Automation is not inevitable; at these prices a cost-minimising
  firm does not automate at all.
* `automation_not_always_full` (NEGATIVE): at stated interior prices
  full automation costs strictly more than the optimum, so "automate
  everything" is not the derived choice either.
* `witness_nonvacuous`: at `wL = 10`, `cM = 4`, `k = 12` the derived
  optimum is `aStar = 1 / 2` with unit cost `17 / 2`, below both
  corners.

**Built on.** Stage 1418 in prose (the task classification whose
aggregate fraction is chosen here); Stage 251
(`AutomationOwnership.income_total` -- whatever fraction is chosen,
total household income is the revenue split, not created by the
choice). No result of either is needed in the proofs, and none is
cited as if it were.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| human labour cost per unit `wL` | optimal automated fraction `aStar` |
| machine cost per unit `cM` | exact cost gap at every other fraction |
| adjustment-cost scale `k > 0` | corner conditions at `a = 0` and `a = 1` |
| quadratic adjustment-cost form | comparative statics in `wL` and `cM` |

**Status: PARTIAL.** One firm's automation choice is derived exactly
from supplied costs. Wages, machine prices and the adjustment scale
are not derived; there is no competition, no entry, no general
equilibrium and no dynamics of learning by automating. Those belong
to Stages 1420--1421 and the equilibrium milestones.

**Not claimed.** That any real firm faces these costs, that
automation will or will not happen in any real sector, or any
employment effect.
