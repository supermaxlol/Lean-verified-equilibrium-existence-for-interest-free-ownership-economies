# Stage 1433 — OwnershipConcentrationUnderAutomation

# Ownership concentration under automation (Stage 1433)

Roadmap 1417--1466, Milestone 24 (1432--1436), Stage 1433:
characterise concentration under unequal initial ownership and
returns. Two households hold shares `x` and `1 - x`; concentration is
the Herfindahl index `x^2 + (1 - x)^2`.

**Results.**

* `herfindahl_eq`: the index equals `1 - 2 * x * (1 - x)`.
* `herfindahl_bounds`: on `[0, 1]` the index lies in `[1/2, 1]`,
  minimised at equality and maximised at monopoly ownership.
* `dividend_gap`: the dividend gap between the households is
  `(2 * x - 1) * profit`.
* `monopoly_persists_NEGATIVE` (NEGATIVE): starting from share `1`
  with pro-rata issuance, the owner keeps share `1` and the other
  household keeps `0` at every date, however fast autonomous capital
  grows; automation alone does not deconcentrate.
* `witness_concrete`: share `3/4` gives index `5/8` and, at profit
  `80`, dividends `60` against `20`.

**Supplied:** initial share, profit, growth rate.
**Derived:** index formula and bounds, dividend gap, the NEGATIVE and
the witness arithmetic.

**Built on.** `AutomationOwnership.pro_rata_preserves` (Stage 251),
cited as proved there. Stage 1432 is the prose predecessor.

**Status: PARTIAL.** Two-household concentration arithmetic is proved
as stated. Not yet joined: many households, unequal returns compounding
shares, market power from concentration, political feedback.

**Not claimed.** No claim about concentration in any real economy or
that returns are equal across holders.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`CaptureConcentration.herfindahl_ge`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
