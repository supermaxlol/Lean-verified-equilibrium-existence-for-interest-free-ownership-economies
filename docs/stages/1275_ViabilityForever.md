# Stage 1275: ViabilityForever

**Label: PARTIAL.** Dated forever-viability characterised exactly:
cumulative criterion, reserve equal to the supremum prefix deficit,
dated rent-versus-upkeep form, shock permanence NEGATIVE with
explicit failure bound, infinite kernel. Budget, paths, floor and
clearing are supplied; the equilibrium-path instantiation is an
interface, not an import (Stage 1271 not landed at drafting time).

## Built on

- 1156 `ComputeProjectViabilityPath`: `Viable`,
  `viable_iff_cumulative`, `netUpkeep`,
  `finite_reserve_negative_upkeep`, `constant_case_1139`.
- 1204 `ComputeSystemViability`: `SystemViable`,
  `system_viable_iff_cumulative`, `ViabilityKernel`, `SystemState`.
- 1246 `ComputeEquilibriumViability`: `viabilitySlack`,
  `governanceBudget`, `governance_decision_preserves_viability`
  (first leg only; acceptance/boundary bundles not re-bundled).
- 1139 `OWRVUpkeepBridge`: `sustainable_iff`,
  `obsolete_unsustainable`, `projectSys`. Only OWRV route; the
  library is never imported directly.
- 1205 `PostShockComputeRecovery`:
  `repeated_shocks_no_recovery` retained as a cited boundary leg.
- 1140 `FormationLedgerCore.bufferNeeded` (finite-list buffer).
- 1149 `Budget` (`net`/`cash`/`reserve`), 1150 `shortfall`.

## Declarations (24, `#print axioms` each)

Definitions: `ViableForever`, `SystemViableForever`,
`prefixDeficit` (supremum prefix deficit; boundedness is content,
stated as a conjunct wherever the value is used), `InfiniteKernel`
(intersection of finite-horizon kernels), `shiftBudget`
(re-dated budget for post-shock/post-recovery systems),
`witnessBudget`, `witnessBudgetShocked`.

Theorems:

- `viable_forever_iff_cumulative` (headline): forever-viability iff
  clearing every date, cumulative shortfall bound every date,
  cumulative cash inequality every date, reserve integrity every
  date. The quantifier step over 1156 is short and the header says
  so; novelty is in the reserve, rent, shock and kernel results.
- `system_viable_forever_iff_cumulative`: aggregate form, shared
  reserve counted once at every horizon.
- `reserve_criterion`: cash leg forever iff prefix deficits bounded
  above and `prefixDeficit f ≤ R`. Reserve exactness.
- `bufferNeeded_append_singleton`, `reserve_criterion_buffer`:
  `bufferNeeded` on the first `T` flows never exceeds `R` for any
  `T` iff the forever cash criterion holds — closing the
  finite-list-only gap in the 1140/1204 financeable form.
- `deficit_boundary_cases`: summable deficits `-(1/2)^t` covered
  by reserve exactly `2` (`prefixDeficit = 2` proved); harmonic
  deficits `-1/(t+1)` tend to zero yet defeat every finite reserve
  (dyadic block bound `∑_{s<2^n} 1/(s+1) ≥ 1 + n/2`).
- `rent_covers_upkeep_dated`: dated 1139 — cumulative rent less
  upkeep never below opening cash, plus replacement feasibility,
  clearing, reserve integrity, gives forever-viability. Cumulative
  form is exact; no average iff claimed.
- `average_rent_sufficient`: eventually linear cumulative net rent
  (positive average) implies bounded prefix deficits and a finite
  covering reserve. Sufficiency only; stated without liminf API.
- `constant_case_forever`: constant rate/receipts recover
  `δB ≤ r ∧ q·δB ≤ g`, constant-path forever-viability, and OWRV
  kernel non-emptiness, cited from 1156/1139.
- `shiftBudget_paths`, `viable_shift`: shifting re-dates net, cash,
  reserve and viability exactly.
- `shock_below_upkeep_kills_forever` (NEGATIVE): net upkeep above
  a positive floor from `t₀` onward implies failure at some finite
  `t₀ + T` from any finite reserve, bound
  `cash t₀ + q·(Kc t₀ − B) < T·s`. Transport of 1156's NEGATIVE to
  the shifted system.
- `shock_kernel_empty`: constant-case kernel emptiness, 1139
  `obsolete_unsustainable` cited.
- `recovery_then_forever`: viability through re-entry plus
  forever-viability of the shifted system gives forever-viability;
  1205 repeated-shocks boundary retained. Closes 1246's one-date,
  supplied-reserve re-entry gap.
- `infinite_kernel_characterised`: membership form; reserve
  `≥ prefixDeficit f` when bounded; empty when unbounded; forward
  invariance of the reserve/stock legs along the dated flow (1204
  state limits named: inert `s`, static goods stock).
- `governance_cost_preserves_forever`: dated governance cost
  preserves forever-viability iff cumulative cost fits
  `viabilitySlack` at every date (1246 at all `T`).
- `viability_forever_witness` (non-vacuity, see below).

## Non-vacuity witness

`Kc = 4` constant at floor `B = 4`, wear `1/4`, investment `1`
exactly replacing wear, clearing always true. Rent
`3 + (1/2)^t` (dated, non-constant), upkeep `2`, opening cash and
reserve zero: `witnessBudget` is viable forever via
`rent_covers_upkeep_dated`, every hypothesis discharged on the
numbers. Reserve criterion met exactly: summable deficit path has
`prefixDeficit = 2` and reserve `2` covers it. Shocked variant
rent zero from date `2` has net upkeep `2 ≥ 1` thereafter and
fails at a finite date by the shock NEGATIVE with `s = 1`,
`t₀ = 2`, bound stated in the theorem.

## Supplied vs derived

Supplied: budget/paths or equilibrium-path instantiation, floor,
clearing, shock form, governance cost path. Derived: forever
criterion, reserve exactness, dated rent-versus-upkeep criterion,
failure bound, infinite kernel and its dichotomy.

## Not claimed

Stochastic/almost-sure survival or invariant law (Milestone 6;
`expected_viability_not_viability` retained), infinite-horizon
governance (Milestone 7), endogenous investment/finance-in,
welfare, real-economy numbers. Average rent form is sufficient,
not necessary. Manifest/lakefile/axiom-log entries follow CI
confirmation.

## Deviations from design

- 1271 path and 1252 stocks not imported (1271 not landed;
  instantiation named as interface in header). Imports are exactly
  1156, 1204, 1246, 1139 bridge, 1205.
- Average form stated as eventually-linear cumulative rent rather
  than liminf, avoiding liminf API while keeping the content.
- `shiftBudget`/`viable_shift` added as the transport mechanism for
  shock and recovery; declaration count 24 against design 10–12
  (definitions, buffer lemmas and witness budgets included).

## Composition update: Stage 1271 imported and used

Stage 1271 `FiniteToInfinite` is now imported.
`viable_forever_on_infinite_equilibrium_path` applies its
`canonical_path` for the infinite equilibrium path and invariant
domain floors at every date, then the headline cumulative
criterion for forever-viability of the initial budget along the
equilibrium compute-capital path. The compute-stock dynamics,
clearing, cumulative shortfall, cumulative cash and reserve
integrity legs are named interface hypotheses. Deriving them
from the equilibrium step is OPEN: Stage 1271 does not identify
budget cash and reserve with dated stocks, and does not
decompose compute-capital motion into wear, replacement and
obsolescence. Label remains PARTIAL.

## Backfill pair

Check-first: the existing witness proved forever-viability by
`rent_covers_upkeep_dated`, not by the headline by name, and the
shock NEGATIVE did not isolate one named headline leg on the
same model. Added `viable_forever_iff_cumulative_witness`
(headline applied by name to `witnessBudget`, cumulative legs
exported) and `viable_forever_NEGATIVE_dropping_hclear` (same
budget, stock, investment and rates; only the named clearing
leg `hclear` dropped via `Clearing := fun _ => False`;
shortfall, cash and reserve legs still hold, forever-viability
fails). Additions only; label remains PARTIAL; budget, paths,
floor and clearing remain supplied.
