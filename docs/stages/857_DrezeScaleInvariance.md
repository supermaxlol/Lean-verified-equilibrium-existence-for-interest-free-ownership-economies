# Stage 857 — DrezeScaleInvariance (cross-date price rescaling, the Drèze 1974 shareholder objective, and Fisher unanimity)

Status: **PARTIAL**. Existence and scale invariance use a supplied continuous scale covariant MRS field. That field is not derived from household optimisation. Fisher unanimity assumes shareholders already agree on it.

File: [`formal/DrezeScaleInvariance.lean`](../../formal/DrezeScaleInvariance.lean) (9 audited declarations; imports OwnershipLiquidityEfficiency). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

In incomplete-market sequential economies (`SequentialEconomy`, Stage 840; `IntegratedOwnershipEconomy`, Stage 846), each operating date `d` is normalised independently on the unit simplex (`∑ g, p (d, g) = 1`). Because household date-`d` budgets are homogeneous of degree zero in date-`d` prices, rescaling `p (d, ·) ↦ c d • p (d, ·)` (`c d > 0`) leaves every household's budget set identically unchanged. However, summing cross-date values at unit normalisation weights (`val p y = ∑ d, vd p d y` and `fundObj`) makes firm and fund objectives depend on the date-by-date price normalisation — the classical firm-objective problem in incomplete markets (Drèze 1974; Grossman–Hart 1979).

Stage 857 proves both the exact negative diagnostic for Stage 846's fixed-weight objective and the complete scale-invariant Drèze (1974) resolution.

## Proved

- **Diagnostic counterexample (`stage846_not_rescale_invariant`)**:
  Explicitly confirms the Drèze (1974) / Grossman–Hart (1979) critique for unit-weighted `val p`: on `diagY = {(-t, 2 t) | t ∈ [0, 1]}`, rescaling date-1 prices from `c₁ = 1` to `c₁ = 1/4` leaves every date-by-date household budget inequality strictly identical, yet flips the unique `val p`-maximising production plan from full operation `(-1, 2)` to complete shutdown `(0, 0)`.
- **Scale-covariant Drèze (1974) enterprise and fund valuation (`dreze_val_rescale_invariant`, `dreze_fund_rescale_invariant`)**:
  Defines `IsScaleCovariant d₀ Λ`: shareholder nominal marginal-rate-of-substitution (MRS) discount factors obeying `Λ i p d₀ = 1`, `Λ i p d > 0`, and `Λ i (rescaleP c p) d = (c d₀ / c d) * Λ i p d`. Proves that under any scale-covariant `Λ`:
  - `drezeVal θ Λ (rescaleP c p) y = c d₀ * drezeVal θ Λ p y`, so enterprise optimal production sets are strictly invariant to every positive per-date price rescaling `c : D → ℝ`; and
  - `drezeFundObj` is homogeneous of degree `1` in `c d₀` and both fund IC and physical-reserve constraints are strictly invariant to arbitrary positive per-date rescalings `(p, v) ↦ (rescaleP c p, c d₀ • v)`.
- **Exact equilibrium scale-invariance and general multi-agent existence (`dreze_equilibrium_rescale_invariant`, `dreze_sequential_equilibrium_exists`)**:
  Proves via Kakutani / `joint_gnd` that for any finite `SeqEconomy` (`I, J, D, G`) with semistrictly quasi-concave utilities and any continuous scale-covariant consumption-dependent shareholder MRS field `Λ i (x i) p d`:
  1. a full Drèze sequential equilibrium `(p, x, y)` exists in which households optimise over unbounded date-by-date budgets, enterprises maximise their endogenous shareholder-weighted Drèze objective evaluated at equilibrium consumption `x`, all owners remain strictly solvent at every date, and all goods markets clear; and
  2. for EVERY strictly positive per-date rescaling `c : D → ℝ` (`∀ d, 0 < c d`), `IsDrezeSeqEq E Λ (rescaleP c p) x y` holds identically — eliminating all dependence on cross-date price normalisation conventions.
- **Fisher separation / shareholder unanimity (`dreze_fisher_unanimity`)**:
  When all shareholders share a common market-implied discount factor `Λ i p d = lw d` (as in Stage 852's spanning interior liquid ownership equilibrium), `drezeVal` collapses to `∑ d, lw d * vd p d y` independently of ownership weights `θ`, and every shareholder agrees unanimously on enterprise production choices.
- **Concrete heterogeneous-MRS Drèze witness (`dreze_heterogeneous_mrs_witness`)**:
  Constructs an explicit 2-household (`logU`), 2-date, 1-enterprise (`drezeY = {(-t, 3/2 t)}`, 50–50 ownership) incomplete-market witness where the two shareholders strictly disagree on intertemporal MRS (`2` vs `2/9`: household `false` strictly prefers full operation while household `true` strictly prefers shutdown), yet the 50–50 Drèze shareholder objective uniquely selects `y* = (-1, 3/2)` strictly invariant to every positive price vector `(p₀, p₁)` and every per-date rescaling `(c₀, c₁)`.

## Not claimed

- That shareholders unanimously agree on firm production plans when markets do not span operating states: `dreze_heterogeneous_mrs_witness` explicitly demonstrates strict shareholder disagreement resolved by ownership-weighted Drèze valuation.
- That Stage 846's fixed unit-weight `val p` / `fundObj` are scale-invariant (explicitly disproved by `stage846_not_rescale_invariant`).

## Witness and NEGATIVE (backfill)

No concrete witness/NEGATIVE backfill pair and no separate `Witness857` module were present (`stage846_not_rescale_invariant` and `dreze_heterogeneous_mrs_witness` are headline diagnostic/witness results, not a backfill pair), so both were added; the PARTIAL label above is aligned with the formal header and is not upgraded. `dreze_fisher_unanimity_witness` applies `dreze_fisher_unanimity` by name with two shareholders holding equal weights `θ = 1 / 2`, two dates, unit prices and a common discount kernel `Λ i p d = lw d` (`lw false = 1`, `lw true = 1 / 2`), exporting the collapse of `drezeVal` to the common discounted value and shareholder-ranking agreement. `dreze_fisher_unanimity_negative_drop_hθsum` is the same model with the named hypothesis `hθsum : ∑ i, θ i = 1` dropped (`θ = 1` for both shareholders): at `y = 1`, `drezeVal` double-counts the common discounted value (`3 ≠ 3 / 2`), so the collapse fails without `hθsum`.
