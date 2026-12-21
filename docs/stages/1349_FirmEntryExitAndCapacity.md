# Stage 1349: FirmEntryExitAndCapacity (firm entry, exit and capacity)

File: `formal/FirmEntryExitAndCapacity.lean` (930 lines; 27 declarations including the
`FirmCapacityEq` structure, 27 qualified `#print axioms` lines; imports
`ComputeOperatorEntryExit`, `OperatorCapacityInvestment`, `LongRunComputeIndustryEquilibrium`,
`ComputeReplacementPolicy`, `HardwareObsolescenceShocks`, `Mathlib.Tactic` — all landed
modules, no draft imports). Status: **PARTIAL**, draft, integrated in v2.32.

Closure-map target (Milestone 7, firms/production/markets): base Stage 1157 entry/exit
hysteresis, Stage 1161 capacity investment, Stage 1163 long-run industry; gap entry/exit inside
one equilibrium tuple, with obsolescence. This stage joins them on one tuple: `FirmCapacityEq`
carries a single active set, capacity vector, dispatch, price and additions vector that
simultaneously form a Stage 1157 `EntryEq` (clearing on the active set, no profitable entry at
the post-entry price, no profitable exit at salvage) and satisfy the Stage 1163 long-run
conditions (dispatch at capacity, replacement-exact additions, zero economic profit after the
holding/replacement charge `u`, no inactive firm facing a price above full unit cost), with
capacity zero off the active set. Entry, exit and capacity are statements about the same
equilibrium object. The canonical state of Stage 1317, firm joint optimality of Stage
1319, the production network of Stage 1347 and endogenous prices of Stage 1348 are
referenced in prose only, not imported; deriving `a`, `X`, `M` and the tuple inside that state
is the named open interface.

**Results.**

* `firm_capacity_eq_clears`, `firm_capacity_eq_to_long_run`, `firm_capacity_eq_accounts`:
  clearing is unmasked (capacity is already zero off the active set), the joined tuple is a
  Stage 1163 `LongRunEq` on the nose, and its accounts hold: price times total capacity is
  spending, spending is exactly operating cost plus holding/replacement charges (`dispatchCost`
  cited), additions aggregate to the outflow rate times total capacity.
* `active_price_and_salvage_cover`: an active firm with positive capacity faces price exactly
  `c j + u j`, and amortised salvage `S j / T` is covered by holding/replacement rent `u j *
  cap j` alone. No-exit is funded by the reproduction charge, not operating rent.
* `inactive_firm_bounds`: an inactive firm holds no capacity, faces a price at most full unit
  cost, and its post-entry rent is at most amortised entry cost `F j / T` (Stage 1157
  `zero_profit_boundary`).
* `entry_profitable_and_financeable`, `cum_rent_const`, `entry_exit_thresholds_amortised`:
  entry exactly when cumulative post-entry rent exceeds the sunk entry cost and entry is
  financeable (Stage 1157 `entry_threshold`, Stage 1140 `CashSafe`/`bufferNeeded`); at constant
  per-date rent the cumulative and amortised entry and exit thresholds coincide
  (`exit_threshold` cited).
* `hysteresis_band_in_firm_eq_NEGATIVE` (NEGATIVE): salvage below entry cost gives a nonempty
  band of rents triggering neither entry nor exit, of width exactly `(F j - S j) / T`. Rent
  does not pin activity; history does. `band_collapses_at_equal_salvage`: width zero at `S j =
  F j`, strictly increasing in the wedge — sunkness alone measures the history dependence.
* `zero_charge_active_forces_nonpos_salvage`: active firm, positive capacity, zero reproduction
  charge ⇒ `p = c j` and `S j ≤ 0` (`zero_profit_boundary` cited); positive salvage at
  marginal-cost pricing is unstable to exit.
* `entry_lowers_price_and_exit_raises_price`, `entry_can_destroy_incumbent_viability_NEGATIVE`
  (NEGATIVE): entrant capacity strictly lowers the full-regime price and incumbent rent, exit
  raises it back (`entry_lowers_price` cited), and parameters exist where entry pushes
  incumbent rent below its amortised salvage threshold (`entry_can_cause_exit` cited). Free
  entry does not preserve incumbent viability.
* `nash_capacity_below_firm_eq`, `nash_total_leaves_entry_incentive`,
  `nash_gap_exact_in_firm_eq`: with at least two identical firms, Stage 1161 symmetric Nash
  total capacity is strictly below the joined equilibrium total `M / (c₀ + u₀)` by exactly `M /
  (n * (c₀ + u₀))` (Stage 1163 `long_run_aggregate_unique`, `nash_gap_exact` cited), and at the
  Nash total entry-deterrence fails, so an inactive firm strictly gains from entering. Finite-
  firm restraint is what entry undoes.
* `obsolescence_raises_replacement_and_widens_band`: required replacement splits by cause, an
  obsolescence step-up raises it by the step times the stock (Stage 1150
  `required_decomposition`, `obsolescence_raises_required`), funding wear alone shrinks
  capacity (`wear_only_reserve_shortfall`), and a fall in salvage strictly widens the
  hysteresis band.
* `obsolescence_scraps_capacity_NEGATIVE` (NEGATIVE): new-technology price below running cost
  makes running value negative, scrap value zero, and the whole hardware cost is lost (Stage
  1138 `negative_running_value_at_zero_scrap`). Positive-salvage exit is not always available.
* `fixed_entry_cost_uncovered_NEGATIVE` (NEGATIVE): positive sunk entry cost cannot be covered
  at exact zero economic profit; covering it needs the price band `p ≥ c j + u j + F j / cap
  j`, contradicting the active price (Stage 1163 `fixed_entry_cost_breaks_exact_zero_profit`).
  The frictionless long run is the zero-entry-cost case.
* `exists_firm_capacity_eq_symmetric`: identical firms, any supplied nonnegative split
  totalling `M / (c₀ + u₀)`, shared inputs slack at the split, salvage covered firm by firm ⇒
  joined equilibrium, every firm active at price `c₀ + u₀`. Symmetric existence proved, not
  only witnessed.
* `split_not_pinned_NEGATIVE` (NEGATIVE): splits `![1, 0]` and `![0, 1]` on two identical firms
  are both joined equilibria at the same price and total, different capacity vectors.
  Aggregates pinned, holder not. `entry_active_set_not_pinned_NEGATIVE` (NEGATIVE): Stage 1157
  `active_set_not_pinned` restated — costless entry also leaves who is active unpinned.
* `firm_entry_exit_capacity_headline`: accounts, active price and salvage cover, inactive
  bounds and the hysteresis band at one tuple.
* `witness_1349`, `witness_1349_accounts`: explicit two-firm instance, one active (unit
  capacity, price `2` at full unit cost `1 + 1`, additions half of capacity, amortised salvage
  `1` below amortised entry cost `3`) and one inactive, every hypothesis proved; accounts
  verified on it with the stated numbers (spending `2`, total additions `1 / 2`).

**Built on.** Stage 1157 (`EntryEq`, `entry_threshold`, `exit_threshold`, `hysteresis_band`,
`zero_profit_boundary`, `entry_lowers_price`, `entry_can_cause_exit`, `active_set_not_pinned`),
Stage 1161 (`nash_markup_and_underinvestment`, `entry_deterrence_boundary`), Stage 1163
(`LongRunEq`, `long_run_characterisation`, `long_run_aggregate_unique`, `nash_gap_exact`,
`fixed_entry_cost_breaks_exact_zero_profit`), Stage 1150 (`required_decomposition`,
`obsolescence_raises_required`, `wear_only_reserve_shortfall`), Stage 1138 (`negative_running_value_at_zero_scrap`);
through them Stage 1155 `ClearsAt`, Stage 1140 `CashSafe`/`bufferNeeded`, `dispatchCost`. Every
cited name and signature grep-verified in `lean-work/formal/`; named arguments supplied
explicitly for section-implicit parameters. Originals imported and cited, not re-derived. Draft
Stages 1317/1319/1347/1348 prose only.

## Supplied versus derived

| Supplied | Derived |
|---|---|
| Firm set `J`, shared inputs `ι`; operating costs `c`; holding/replacement charges `u`; entry costs `F`; salvage `S`; requirements `a`; shared capacities `X`; spending `M` (demand); horizon `T`; outflow rate `delta` (capacity technology) | The join `FirmCapacityEq` and its clearing/long-run projections |
| In general the equilibrium tuple itself (heterogeneous existence not proved) | Accounts: `p * ∑ cap = M`, spending split, additions aggregate |
| Symmetric existence: the capacity split, its total, shared-input slack, firm-by-firm salvage cover | Active price `p = c j + u j`, salvage cover by reproduction rent, inactive bounds, zero-charge salvage sign |
| Rent path, subscriptions, outside option, cash-flow list in the financeability leg | Amortised = cumulative thresholds; band width, collapse, widening under salvage fall |
| Obsolescence path, step, stock path, new-technology price | Entry/exit price and rent effects; Nash gap exact size and entry incentive at Nash total |
|  | Symmetric existence; split and active-set multiplicity; witness and its accounts |

Status: **PARTIAL**.

## Gaps and CI risks

Gaps: heterogeneous existence (costs, entry costs, salvage all firm-specific) not proved; no
embedding in the Stage 1317 canonical state, so `a`/`X`/`M` are not derived from the Stage 1347
network or Stage 1348 prices; entry is one-firm-at-a-time (no coalitional entry); exit is at
salvage only (no insolvency/resolution); thresholds are undiscounted; no dynamics, stability or
convergence of entry/exit; no welfare ranking. No false statement found in the prior draft; the
fixed-entry-cost iff was parenthesised, nothing weakened.

CI risks (no local build run; CI compiles the integrated library): witness and split proofs rely on
`fin_cases`/`simp` reducing `![1, 0]`/`![0, 1]` applications and `Finset.sum_fin_eq_sum_range`
sums; `change`/`show` steps in `exists_firm_capacity_eq_symmetric` rely on beta/delta defeq of
`rent` and the constant cost functions; `cum_rent_const` relies on
`Finset.sum_const`/`nsmul_eq_mul` normal form; `entry_active_set_not_pinned_NEGATIVE` restates
the cited type with explicit `(1 : ℝ)` annotations and must match definitionally;
`div_lt_iff₀`/`lt_div_iff₀` names as used in landed modules. Unused hypothesis `hM` in
`exists_firm_capacity_eq_symmetric` may warn, not fail. All imports are landed modules; no
draft-import risk.

## Not claimed

Existence for arbitrary heterogeneous costs, entry costs and salvage values; coalitional entry;
insolvent exit or resolution; discounted continuation value; stability or convergence of
entry/exit dynamics; welfare ranking; embedding in the canonical state of Stage 1317; network
clearing or endogenous prices from draft Stages 1347 and 1348; any number about a real economy.

## Priority 1 and 3 audit

`firm_entry_exit_capacity_headline_witness` now applies the headline to the two firm witness. Firm zero is active. Firm one is inactive. The existing NEGATIVE results use the same firm equilibrium model.

## Backfill audit (2026-12-21)

Label PARTIAL, aligned with the formal header; not upgraded. Pair already
present, so no Lean change:
`firm_entry_exit_capacity_headline_witness` applies
`firm_entry_exit_capacity_headline` by name at the two-firm witness, and
the `*_NEGATIVE` theorems are same-model NEGATIVEs. Count corrected
above and verified: 930 lines (was stated 890), 27 declarations and
27 qualified `#print axioms` lines (was stated 26/26); stale
`drafts/1349/` path corrected to `formal/`. Not compiled in this round
(no local compile run; CI compiles the integrated library); no compiled
claim was present in the formal header.
