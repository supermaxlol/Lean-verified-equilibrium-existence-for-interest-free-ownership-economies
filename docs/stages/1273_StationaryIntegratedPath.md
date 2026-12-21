# Stage 1273 — StationaryIntegratedPath

**Label: PARTIAL.** Stationary path of the derived-context
economy in a named regime; identification with Stage 1184
aggregates only where regimes overlap.

## Settlements first

- **Adequacy:** Stage 1186 aggregates fail adequacy in the
  Stage 1254 domain and are not used. Repaired instance is
  Stage 1256's stationary witness economy (θ = 2/7, unit
  stocks, Cstar = 1 ≤ Kc = 1, allocation and residual compute
  investment each exactly replacing outflow).
- **Labour:** derived labour at the witness is L = 1/4, not
  the unit labour of Stages 1175/1184. Identification with
  1184 closed forms only under named `sel.L = 1` plus bill and
  ratio equations; spending share holds at derived labour.
- **Constancy:** on named projection `projState` (stocks,
  shares, hours, constitution, access, serviceable, cash,
  reserve); budget/book/history excluded. Structure carries a
  full self-step, stronger than projection constancy.
- **Growth:** stationary headline; balanced growth not claimed.

## Declarations (9)

`projState`, `StationaryIntegrated`,
`stationary_path_from_supplied_regime_point` (headline: stationary object +
constant finite equilibrium every horizon + constant infinite
path with regime/consistency/clearing), `stationary_balances`
(both replacements exact, shares fixed by share step),
`stationary_identification`, `stationary_unique_aggregates`,
`stationary_not_free_integrated` (NEGATIVE: underfunded
replacement, α+γ ≥ 1 wage boundary, interior shares under full
sale force equal patience), `stationary_regressions`
(δ = 1 forms; γ = 0 recovers Stage 1131 capital),
`stationary_witness` (non-vacuity: all headline hypotheses at
Stage 1256 instance, L = 1/4, C = 1, Y = 4, K = Kc = 1).

## Supplied / derived

Supplied: validity, menu, bounds/floors, stationary regime
point (domain + regime + self-step) as named hypothesis.
Derived: stationary object, constant paths, balances, spending
share, conditional 1184 identification/uniqueness.

## Not claimed

Stationary point existence at general parameters (successor
adequacy / return-regime persistence remnants, Stages
1251/1254), balanced growth, convergence (1274), distribution
uniqueness, governance inside loop, 1186 aggregates stationary.

## Risks

Not compiled; CI integrated library build. `stationary_balances`
`linarith` relies on anonymous-selection projections reducing
to `alloc`/`invCOf` atoms in the `StepWith` equations.
Component index for Euler leg of 1184 `stationary_aggregates`
counted from statement. Imports: EndogenousFiniteHorizonExistence,
StationaryPartialDepreciationComputeGE (1175/1131 names arrive
transitively; unused-import lint possible if checker wants
direct imports for qualified names used only via those).

## Stricter audit fix

Identity legs are removed from `stationary_balances`.
Spending share, caps and labour aggregation replace them.
`stationary_not_free_witness` inhabits the NEGATIVE.
Zero saving does not fund replacement at explicit numbers.
Unequal patience shares are not fixed under full sale.
The wage boundary is evaluated at a separate instance.
Status remains PARTIAL.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.

## Backfill check (witness + NEGATIVE pair)

Pair already present; no formal addition made. Witness
`stationary_witness` applies the headline
`stationary_path_from_supplied_regime_point` by name at the Stage
1256 stationary instance (derived labour `1/4`, compute quantity
`1`, output `4`, unit stocks). NEGATIVE
`stationary_not_free_integrated` drops the named funding/regime
condition: replacement bills above saving plus retained cash admit
no funding identity, with the wage boundary and equal-patience
legs; inhabited at explicit numbers by
`stationary_not_free_witness`. Qualified `#print axioms` lines: 10
(supersedes the declaration count above). Existence of a
stationary regime point at general parameters remains OPEN. Label
unchanged: PARTIAL, no upgrade.
