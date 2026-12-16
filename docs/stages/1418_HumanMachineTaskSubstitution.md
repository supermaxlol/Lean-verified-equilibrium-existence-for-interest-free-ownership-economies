# Stage 1418 — HumanMachineTaskSubstitution

# Human--machine task substitution (Stage 1418)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1418: model which
tasks are automated, complemented or retained by humans. Automation
acts on tasks, not on "labour" as a single block, so this stage works
at task level first and aggregates second.

The restricted layer has two parts. At task level, each task has a
supplied human cost and a supplied machine cost; a task is automated
exactly when the machine is no more expensive, and the total saving
from automating exactly those tasks is derived, task by task, never
negative. At aggregate level, a supplied automated fraction `a` of
tasks leaves human labour per unit output `(1 - a) * lH + a * r`,
where `lH` is human labour per unit when nothing is automated and `r`
is residual human oversight per automated unit. The endpoints, the
monotonicity and the exact condition for zero human labour are
derived. Which tasks machines can in fact perform, and at what cost,
is supplied here and is an empirical and engineering question, not
settled by this layer.

**Results.**

* `saving_nonneg`: automating exactly the tasks where the machine is
  no more expensive never raises total task cost.
* `saving_pos_of_strict`: one task where the machine is strictly
  cheaper already makes the total saving strictly positive.
* `labour_at_zero`, `labour_at_one`: the aggregate endpoints --
  nothing automated leaves `lH`; everything automated leaves exactly
  the residual oversight `r`.
* `labour_antitone`: human labour per unit output falls as the
  automated fraction rises, whenever residual oversight is below the
  unautomated labour requirement.
* `labour_strictAnti`: the fall is strict between distinct fractions
  under the same condition.
* `labour_zero_iff`: human labour per unit is zero exactly when every
  task is automated and residual oversight is zero (given positive
  `lH` and non-negative `r`, fraction in `[0, 1]`).
* `full_automation_residual_labour` (NEGATIVE): if residual oversight
  is positive, automating every task still leaves positive human
  labour. "All tasks automated" does not by itself imply "no human
  labour"; oversight, exception handling and accountability are
  labour the task count hides.
* `machine_services_mono`: machine services per unit rise with the
  automated fraction.
* `witness_nonvacuous`: stated numbers at which labour per unit falls
  from `10` to `1` at full automation with residual oversight, and to
  `0` only when the residual is also zero.

**Built on.** Stage 251 (`AutomationOwnership.income`,
`income_total`, `assetless_tendsto_zero` -- as the labour share
vanishes, income tends to the ownership share; this stage supplies
the task-level reason a labour share can fall, without re-deriving
the income split).

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| human and machine cost of each task | which tasks are automated |
| automated fraction of tasks | total cost saving and its sign |
| unautomated labour per unit `lH` | human labour per unit at each fraction |
| residual oversight per automated unit `r` | exact zero-labour condition |
| machine services per automated unit | monotonicity in the automated fraction |

**Status: PARTIAL.** Task classification by supplied costs, the
saving sign, and the aggregate labour path with its zero condition
are proved as stated. Task creation, reinstatement of new human
tasks, complementarity raising the value of retained tasks, and any
wage response are not in this layer; they belong to Stages
1419--1420 and to empirical work.

**Not claimed.** That any real task set has these costs, that
displacement dominates reinstatement in any real economy, or any
employment number.
