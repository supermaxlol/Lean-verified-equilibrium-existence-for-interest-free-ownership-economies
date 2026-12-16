# Stage 1443 — WageToOwnershipIncomeTransition

# Wage to ownership income transition (Stage 1443)

Roadmap 1417--1466, Milestone 26 (1442--1446), Stage 1443: derive the
transition from wage income to productive ownership income. A household
starts with stated wage income that shrinks geometrically along the
Stage 1442 path, and builds ownership income toward a stated ceiling as
the same factor decays: dividends at date `t` are the ceiling times one
less the shrink factor to the `t`. Total income is then a stated blend
of the starting wage and the ownership ceiling, and the derived content
is exactly when that blend never falls -- the ownership ceiling must at
least replace the starting wage -- and what happens when it does not.

**Results.**

* `income_blend`: total income at date `t` is the shrink-weighted
  starting wage plus the complementary-weighted ownership ceiling.
* `income_bounds`: at a shrink factor in `[0, 1]`, total income always
  lies between the starting wage and the ownership ceiling.
* `full_replacement`: if the ceiling at least replaces the starting
  wage, income never falls below the starting wage, and it tends to
  the ceiling.
* `income_tendsto_ceiling`: at a shrink factor in `[0, 1)`, total
  income tends to the ownership ceiling and wage income tends to zero.
* `wage_to_ownership_income_transition` (headline): blend, bounds,
  no-fall under full replacement and the ceiling limit jointly.
* `partial_replacement_NEGATIVE` (NEGATIVE): starting wage `60`,
  ownership ceiling `40`, shrink factor `1/2`: income is `60`, `50`,
  `45` at dates `0` to `2`, tending to `40`. Ownership income that
  replaces only part of the wage is a permanent income cut, however
  smooth the path.
* `assetless_NEGATIVE` (NEGATIVE): ownership ceiling `0` with starting
  wage `60` and shrink factor `1/2` gives income `30` at date `1` and
  `15` at date `2`, tending to zero -- the dated form of the landed
  assetless leg. Automation without ownership acquisition is
  impoverishment along this path, not transition.
* `witness_concrete`: starting wage `60`, ceiling `80`, shrink factor
  `1/2`: income `60`, `70`, `75`, `77.5` at dates `0` to `3`, rising
  toward `80` without ever falling.

**Supplied:** starting wage income, the ownership income ceiling and
the shrink factor. How the household acquires the ownership behind the
ceiling is not supplied in this layer; that is Stages 1432--1436.
**Derived:** dated wage, dividend and total income, the blend formula,
bounds, the no-fall condition, limits and both NEGATIVEs.

**Built on.** `AutomationOwnership` (Stage 251),
`OwnershipDistribution` (Stage 250), cited as proved there, not
re-derived. Stage 1442 is prose-cited only; the stages are integrated.

**Status: PARTIAL.** The stated-blend transition arithmetic is complete
as stated. Not yet joined: endogenous ownership acquisition, saving out
of wage income to buy claims, prices, heterogeneity across households,
and accumulation of the underlying capital (1444).

**Not claimed.** No claim that any household's ceiling replaces its
wage, that ownership is acquired on this schedule in fact, or about any
real household's income path.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`AutomationOwnership.income_tendsto`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
