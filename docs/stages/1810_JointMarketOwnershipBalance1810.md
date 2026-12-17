# Stage 1810 JointMarketOwnershipBalance1810

Author: Shehzad Ahmed
Status: PARTIAL. Counts unchanged 0 / 2 / 10, no upgrade.

File: `JointMarketOwnershipBalance1810.lean`
Imports: `RestatedStrongTarget1807`,
`FirmContestability1808`, `EulerGovernanceTVC1809`.
Built on Stages 1803 to 1809 only; Stage 1806 duplicate
types are not used as a same-path leg.

Compile: local check exit 0, 0 errors, 0 warnings.
Qualified axiom audits report only propext,
Classical.choice and Quot.sound.

## Results

- Genuine successor `path` in Stage 1803 types.
- `successor_x_nonneg`: successor shares nonnegative under
  nonnegative legacy base, saving amounts and shares,
  mixing in `[0, 1]`, positive post-issuance base.
- `path_simplex`: simplex preservation along the path by
  induction, composing Stage 1805 `successor_sum`.
  Per-date domains are named, not derived.
- `claimPrice_unique_of_clearing`: accounting uniqueness
  of the claim price, not price formation.
- `bridge_price_not_formed_NEGATIVE`: bridge goods prices
  are uniform by definition; no relative price is formed.
- `headline_PARTIAL`: restated Strong target, canonical
  date equilibrium iff `s_eq` and contestability and
  active capacity, esc identification iff esc legacy
  timing, sector slackness iff entry cover, successor
  simplex, earned-floor bound, claim-price uniqueness and
  `ph < 1`, composed from Stages 1804, 1805 and 1807.

## Witness

Two holders, patience `1 / 2` and `1 / 4`, shares
`3 / 4` and `1 / 4`, two sectors capacities `1` and `2`.
Output `3`, aggregate saving `13 / 20`, claim price
`13 / 28`. `headline_witness` applies the headline itself.

## Four tests

1. Witness: heterogeneous two-holder two-sector headline
   application with exact values.
2. NEGATIVE: inactive sector receives positive allocation
   when entry cover fails; legacy `s_eq` fails at the
   restated witness; bridge goods prices do not form
   relative prices.
3. Composition: Stages 1804 `canonical_bridge_PARTIAL`,
   1805 `successor_sum`, `successor_share_le_earnedFloor`,
   `entry_capacity_NEGATIVE`, 1807
   `restated_target_PARTIAL`, `legacy_not_restated`.
4. Hollow: obstructions remain iff right-hand sides, not
   hypotheses; claim clearing is paired with uniqueness
   and the positive-regime bound; definitional price and
   ballot legs are not positive conclusions.

## Not claimed

Goods-price formation, labour or capital market clearing,
Euler payoff pricing, derived uniform issuance intensity,
governance choice, general Strong existence, or any
residual-count upgrade.

## ROIE boundary and translation loss

Recognition does not establish material existence or
material condition. Successor shares, claim price and
bridge coordinates are institutional representations of
the Stage 1803 state, not proof of the underlying
productive condition. Translation from Stage 1803 types
to canonical bridge coordinates is partial: legacy
`s_eq`, contestability, active capacity, esc timing and
entry cover remain exact obstruction conditions, so
meaning is not automatically preserved across the two
representations. Internal consistency of the path and
accounting identities does not establish representational
adequacy for price formation, labour or capital clearing,
or governance choice.
