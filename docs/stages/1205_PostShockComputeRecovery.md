# Stage 1205: PostShockComputeRecovery

**Status: PARTIAL.** Conditional recovery paths on histories without
further bad states (pathwise, Stage 1192 quantifier discipline). The
unconditional recovery probability needs a measure on histories, which
is not constructed. Stage 1204 system viability is bound to the
recovery path in `recovery_path_system_viable`. Its cumulative
conditions are supplied there.

## What this stage does

After a bad state has hit, four things must recover separately: the
compute stock, the service backlog, the reserve, and the ownership
distribution: and they need not recover together, or to the pre-shock
allocation. This stage bounds each recovery, states the exact
criterion on each side, and exhibits hysteresis.

## Results

- `recoveryTime`, `recoveryTime_spec`: first date within `ε` of a
  target stock, attained and minimal when such a date exists.
- `capital_recovery_path`: from a post-shock stock below the lower
  edge `Ilo / δhi` of Stage 1190's invariant band, the gap to that
  edge contracts by at least `1 - δhi` per date on every history
  (explicit bound: initial gap times `(1 - δhi)^t`), the stock stays
  below the upper edge `Ihi / δlo`, and the lower edge is reached to
  within any `ε > 0` in finite steps.
- `backlog_clearance`: spare capacity above arrivals by margin `ε`
  drains a work-conserving backlog by at least `ε` per date and
  clears it in finite steps; arrivals above capacity by `ε` grow the
  backlog at least linearly under every schedule (Stage 1152
  `persistent_overload_diverges`). Stock recovery ≠ service recovery.
- `reserve_refill_tradeoff`: Stage 1199's optimal reserve exists as
  the refill target, and refilling is paid for inside Stage 1149's
  budget identity: distributions + capex + refill = net inflows −
  change in cash + reserve earmarking − reserve draws. A refill of
  at least `r` with non-falling cash caps distributions + capex at
  net inflows − `r` + earmarking − draws. (Restated: the earlier
  form carried draws with the wrong sign and omitted earmarking.)
- `ownership_drift_despite_assumed_capital_convergence`: capital converging back to target
  coexists with ownership concentrating on the most patient type
  (Stage 1181 `patient_concentration`, `lam = 1`): less patient
  shares tend to zero and fall below pre-shock levels.
- `law_recovery_rate`: the two-state law gap is multiplied by
  `(1 - p - q)^n` (Stage 1187 `persistence_gap`); law gap plus a
  capital gap contracting at `1 - δhi` is bounded by the slower rate
  `max |1 - p - q| (1 - δhi)` to the power `n` times initial gaps.
- `recovery_not_restoration` (NEGATIVE): a less patient type's share
  does not return to its positive pre-shock level (limit zero), and
  scrapped capacity has zero continuation value with positive
  stationary mass (Stage 1188 `scrap_region`). The post-shock
  stationary allocation differs from the pre-shock one.
- `repeated_shocks_no_recovery` (NEGATIVE): bad state every date
  (outflow ≥ `δbad`, investment ≤ `I`) bounds the stock by the
  ceiling `I / δbad` plus a geometrically decaying term; ceiling
  below target implies the stock falls below target in finite steps.
  Recovery time vs return time is the exact criterion, both sides
  exhibited (`capital_recovery_path` is the recovery side).
- `recovery_path_system_viable` (composition): the recovery stock
  path is the Stage 1204 aggregate capacity path. Clearing, the
  cumulative shortfall bound, cumulative aggregate cash and reserve
  integrity are supplied. Stage 1204
  `system_viable_iff_cumulative` gives system viability and the
  capacity floor. The same path keeps the recovery bounds.
- `degenerate_recovery`: constant outflow and investment: gap to
  `I / δ` contracts by exactly `1 - δ` per date (deterministic
  benchmark, Stage 1185 form).

13 declarations (1 definition, 12 theorems), each theorem with
`#print axioms`. No sorry/admit.

## Supplied vs derived

Supplied: shock size (initial gap / post-shock stock), policy bounds
`[Ilo, Ihi]`, outflow bounds, spare-capacity margin, budget lines,
patience weights, two-state law parameters. Derived: contraction
bounds, finite clearing/recovery dates, refill frontier identity,
drift limits, slower-rate bound, both NEGATIVE boundaries.

## Not claimed

Recovery probabilities (no history measure); an optimum over refill
speed under a smoothing cost (frontier identity plus target existence
only); partial-issuance (`lam < 1`) drift rates; derivation of the
Stage 1204 cumulative conditions from the recovery policy; any
number about a real economy.

## Batch F hollow audit

PARTIAL conditional recovery legs. Shock, policy, reserve and ownership paths are supplied in the relevant legs. No single recovery equilibrium is constructed. Unconditional recovery probability is OPEN. Exact hollow leg: ownership drift theorem returns assumed capital convergence verbatim, then joins imported concentration.

## Backfill audit

Witness: `capital_recovery_path_witness` applies
`capital_recovery_path` by name at `S = Unit`, total outflow rate
`1 / 2`, constant investment `1`, post-shock stock `0`, band
parameters `Ilo = Ihi = 1`, `δlo = δhi = 1 / 2`: the stock reaches
within `1` of the lower band edge `2` in finite steps and never
exceeds `2`. NEGATIVE: `capital_recovery_path_NEGATIVE` drops the
single named hypothesis `hbelow` (`Kc0 ≤ Ilo / δhi`) in the same
model with post-shock stock `10`; the upper-edge conclusion fails at
`t = 0`. Both carry qualified `#print axioms`. Label: PARTIAL,
retained, not upgraded. Not compiled in this backfill round; no CI
verdict in evidence.
