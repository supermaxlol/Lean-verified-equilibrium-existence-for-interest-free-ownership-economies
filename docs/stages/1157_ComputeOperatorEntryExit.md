# Stage 1157 — Compute operator entry and exit

**Status: PARTIAL.** Integrated in v2.31, compiled in the library; CI compiles the integrated library
(Stages 1154–1156 must land first). No compiled claim is made here.

## What this stage does

Stage 1155 clears a market for a fixed operator set and Stage 1156 locates
an operator's failure date, but nobody enters or leaves. This stage defines
the active set as an equilibrium object (`EntryEq`): Stage 1155 clearing
restricted to active operators, no profitable entry at the post-entry
clearing price, no profitable exit at salvage value. Entry cost `F j` is
sunk; salvage `S j ≤ F j` is recovered on exit, strictly less under
obsolescence/resale discount (Stages 1138/1148). Continuation value is
undiscounted cumulative rent over horizon `T`; one-date thresholds amortise
as `F j / T`, `S j / T`. Deviations are single-operator. Exit is solvent
voluntary exit only (insolvent resolution is Stage 1215).

## Results (11 audited declarations)

- `entry_threshold` — entry taken iff cumulative post-entry rent exceeds
  entry cost and entry is financeable (Stage 1140 `financeable_iff`
  cited): subscriptions cover entry cost, outside option and buffer.
  Profitability and financeability are separate conditions.
- `exit_threshold` — exit strictly preferred iff salvage exceeds cumulative
  continuation rent. Stage 1133 `demand_fall_loss` is the one-operator
  shadow; Stage 1156 `finite_reserve_negative_upkeep` covers continuation
  that is viable at no horizon.
- `hysteresis_band` — `S j < F j` gives a nonempty rent interval with no
  entry and no exit: the zero-profit boundary is a band, not Stage 1133's
  point `p = c`, and the active set is history-dependent.
- `zero_profit_boundary` — active rents at least `S j / T`, inactive
  post-entry rents at most `F j / T`; a marginal active operator forces
  `S j ≤ 0`, so slack clearing with positive salvage is exit-unstable.
- `costless_entry_recovers_1133` — single cost, zero entry/salvage: price
  `= c₀`, quantity `= M / c₀` (`long_run_iff`), zero rent, owners earn
  exactly `ρ` (`owners_earn_patience`).
- `entry_lowers_price` — full-regime price `M / s` strictly falls when
  entrant capacity is added (Stage 1155 `price_regimes` form).
- `entry_can_cause_exit` — constructive witness: incumbent rent covers its
  exit threshold before entry and falls below it after.
- `exists_entry_eq_identical` — identical-operator existence by explicit
  witness. General heterogeneous existence is open (Stages 1164/1244).
- `hysteresis_band_witness` — `hysteresis_band` applied by name at
  salvage `1`, entry cost `3`, horizon `2`.
- `hysteresis_band_NEGATIVE_dropping_hSF` (NEGATIVE) — salvage/entry
  cost swapped (`3`/`1`), dropping only the named hypothesis
  `hSF : S j < F j`; no rent lies in the band.
- `active_set_not_pinned` (NEGATIVE) — two different active sets are both
  equilibria at the same price and quantity; the entry form of Stage 1137
  `split_free`.

## Supplied versus derived

Supplied: operators/costs (1153), capacity menu, entry costs, salvage
values, spending, horizon, shared inputs, budget lines (1149).
Derived: active-set equilibrium, thresholds, hysteresis band, boundary,
1133 recovery, entry externality, identical existence, multiplicity.
Not derived: capacity choice (1163), long-run equilibrium (1164),
discounted value (1165), deterrence (1158), coalitional entry,
heterogeneous existence, insolvent resolution (1215).

## Imports

`DynamicOperatorMarketClearing` (1155), `ComputeProjectViabilityPath`
(1156), `ComputeDemandClearing` (1133), `ComputeProjectFinanceability`
(1140). Stage 1156 is imported for the viability boundary the exit
decision attaches to; its theorems are cited in prose, not re-proved.

Backfill evidence: `hysteresis_band_witness` and
`hysteresis_band_NEGATIVE_dropping_hSF` added in this round (11 audited
declarations in the formal file, up from 9); not compiled and no CI
verdict in this evidence. Label aligned to the formal header
(**PARTIAL**), no mismatch, no upgrade.
