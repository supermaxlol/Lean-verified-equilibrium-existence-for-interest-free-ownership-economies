# Stage 1436 — StableBroadBasedOwnership

# Stable broad-based ownership (Stage 1436)

Roadmap 1417--1466, Milestone 24 (1432--1436), Stage 1436: establish
sufficient conditions for persistent broad-based ownership -- an
ownership floor that the issuance dynamics preserve, so broad
participation is stable rather than a one-off distribution.

**Results.**

* `floor_preserved`: if the target share and the starting share both
  meet a floor `m`, and growth and equal issuance are in the stated
  ranges, the share meets the floor at every date.
* `floor_dividend`: a preserved share floor gives a dividend floor
  `m * profit` at every date.
* `converges_above_floor`: shares converge to a target at or above
  the floor.
* `no_floor_mechanism_NEGATIVE` (NEGATIVE): without equal issuance, a
  household starting below any positive floor stays below it forever;
  broad-based ownership is not self-stabilising under pro-rata rules.
* `witness_concrete`: floor `1/8`, target `1/4`, start `1/2`, growth
  `1`, equal fraction `1/2`: next share `7/16`, above the floor.

**Supplied:** floor, target share, starting share, growth, equal
fraction, profit.
**Derived:** floor preservation, dividend floor, convergence, the
NEGATIVE and the witness arithmetic.

**Built on.** `AutomationOwnership.shareAt_dev`, `rate_nonneg`,
`rate_lt_one`, `pro_rata_preserves`,
`universal_issuance_converges` (Stage 251), cited as proved there.
Stages 1429 and 1432--1435 are prose predecessors.

**Status: PARTIAL.** Sufficient conditions within the issuance model
are proved as stated. Not yet joined: trading that could breach the
floor, population change, enforcement of issuance rules, necessity of
the conditions.

**Not claimed.** No claim that the conditions hold, are enforceable,
or are necessary in any real economy.
**Reuse wiring (overlap audit).** Token cited-leg conjunctions are
removed. `headline_bridge` below wires this stage to the existing
`ConstitutionalIntegrityAndSafeguards.integrity_floor_forever`, used as its proof; that theorem's
hypotheses are supplied, not re-derived here. Local content above
is kept as the stage's own layer; status remains as stated above.
