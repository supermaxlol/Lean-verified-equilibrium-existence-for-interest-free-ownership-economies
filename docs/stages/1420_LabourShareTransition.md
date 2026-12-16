# Stage 1420 — LabourShareTransition

# Labour share transition (Stage 1420)

Roadmap 1417--1466, Milestone 21 (1417--1421), Stage 1420:
characterise wages, labour demand and the labour share as automation
progresses. The roadmap's empirical qualification is kept in view
throughout: a declining labour share does not necessarily mean
declining wages for every remaining worker, and this stage proves
that separation rather than assuming either direction.

The restricted layer follows one automation path. At automated
fraction `a`, the wage bill is `(1 - a) * W0` and capital income is
`K0 + a * G`, where `W0` is the initial wage bill, `K0` initial
capital income and `G` the capital-income gain from full automation.
The labour share is the wage bill over total income. Its endpoints,
its range, its monotonicity and its limit are derived. Separately,
the wage per remaining worker is allowed to rise along the path, and
the exact sense in which share and wage can move in opposite
directions is exhibited at stated numbers. The path itself -- how
fast `a` moves, and whether `G` is in fact positive -- is supplied;
Stage 1419 derives a firm's chosen fraction from costs, and joining
the two is later work.

**Results.**

* `share_at_zero`, `share_at_one`: the share starts at
  `W0 / (W0 + K0)` and ends at `0` when final capital income is
  positive.
* `share_mem_Icc`: at every fraction in `[0, 1]` with positive total
  income, the labour share lies in `[0, 1]`.
* `share_antitone`: the share falls as automation spreads, whenever
  the wage bill and capital terms are non-negative and total income
  stays positive.
* `share_tendsto_zero`: as the automated fraction tends to one, the
  labour share tends to zero, provided final capital income is
  positive.
* `total_income_bridge`: by Stage 251, total household income equals
  revenue at every labour share; automation on this path changes who
  receives purchasing power, not how much there is in total.
* `falling_share_rising_wage` (NEGATIVE, against the conflation): at
  stated numbers the labour share strictly falls while the wage per
  remaining worker strictly rises. A falling labour share does not
  imply falling wages.
* `share_positive_before_full` (NEGATIVE, against premature
  disappearance): at every fraction below one with a positive initial
  wage bill, the labour share is still strictly positive; the share
  reaches zero only at the endpoint of this path.
* `witness_nonvacuous`: stated numbers at which the share falls from
  `2 / 3` to `0` along the path.

**Built on.** Stage 251 (`AutomationOwnership.income_total`,
`income_tendsto`, `assetless_tendsto_zero` -- total income is revenue
at every labour share, and household income tends to its ownership
share as the labour share vanishes). Stage 1419 in prose: the
fraction `a` whose path is followed here is the choice derived there
from relative costs.

**Supplied vs derived.**

| Supplied | Derived |
| --- | --- |
| initial wage bill `W0`, initial capital income `K0` | labour share at each fraction |
| capital-income gain from automation `G` | endpoints, range and monotonicity |
| automation path `a` in `[0, 1]` | limit of the share at full automation |
| wage-per-worker path | separation of share and wage movements |

**Status: PARTIAL.** The share arithmetic along a supplied automation
path is proved, including the share--wage separation. The path, the
gain `G`, wage determination and labour demand as an equilibrium
object are not derived here; no claim is made that any real labour
share follows this path.

**Not claimed.** That wages will rise or fall in any real economy,
that displacement dominates reinstatement, or any date at which a
labour share reaches any value.
