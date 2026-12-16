# Stage 1429 — UniversalProductiveOwnership

# Universal productive ownership (Stage 1429)

Roadmap 1417--1466, Milestone 23 (1427--1431), Stage 1429: study
mechanisms for distributing productive ownership broadly. Universal
ownership is derived as an institutional arrangement (equal issuance),
not assumed to arise from automation.

**Results.**

* `equal_shares_sum_one`: equal shares over a non-empty finite
  household set sum to one.
* `equal_dividend_positive`: at the equal share, positive profit pays
  every household a positive dividend.
* `equal_issuance_converges`: if a positive fraction of new units is
  issued equally while the stock grows, every household's share
  converges to the equal share, from any starting share (Stage 251).
* `pro_rata_never_equalises_NEGATIVE` (NEGATIVE): with zero equal
  issuance, an unequal starting share stays unequal forever; automation
  with pro-rata issuance does not broaden ownership.
* `witness_concrete`: four households, equal share `1/4`, profit `80`
  pays each household `20`.

**Supplied:** household count, profit, growth rate, equal-issuance
fraction, starting share.
**Derived:** equal-share accounting, dividend positivity, convergence,
the NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.universal_issuance_converges` and
`pro_rata_preserves` (Stage 251), cited as proved there.

**Status: PARTIAL.** The equal-issuance mechanism is proved as stated
for one share path. Not yet joined: who issues, legal form of units,
population change, secondary trading undoing equality, governance
rights attached to shares.

**Not claimed.** No claim that equal issuance is adopted, lawful, or
stable under trading; no claim about any real distribution.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`EndogenousWealthDistribution.grant_interior_limit_joined`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
