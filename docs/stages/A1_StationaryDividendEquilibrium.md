# Milestone A1 — StationaryDividendEquilibrium

File: `formal/StationaryDividendEquilibrium.lean` (8 audited declarations;
imports `DividendHours`, `HouseholdSaving`, `ManySaverInvariant`).

Status: **PROVED (stationary state)**. The objective is closed for the
stationary economy. The witness batch below awaits the coordinator compile.
No new compile verdict is claimed here.

## What it proves

Stage 1107 assembled a stationary equilibrium (Stage 1015, `IsStationary`) at
partial depreciation in which each type's non-labour income is its own dividend
`(r - δ) x_i K / μ_i`, hours are chosen given that income, and the saving share
is the patient share `s*` of Stage 1106. This stage packages that construction
as one integrated theorem and adds the conclusions Stage 1107 did not state:
uniqueness of the whole tuple, per-household optimality, and the resource
identity.

- `hoursAt_eq` — bridge lemma: Stage 1106's constant-plan hours at holdings
  `x_i K / μ_i` are exactly Stage 1107's chosen hours on dividend income.
  One rewrite: `(R - 1) a0 = (r - δ) x_i K / μ_i` for `R = 1 - δ + r`.
- `ratio_eq_ks` — exact replacement alone pins capital per unit of labour:
  at any stationary state with saving share `s > 0`, `K / L = ks A α s δ`
  (Stage 1008). No wage-only type and no labour-supply hypothesis are needed;
  this is the step that makes uniqueness provable without the Stage 1014
  hypotheses, which the dividend economy does not satisfy.
- `equilibrium_exists_unique` (headline) — under Stage 1107's hypotheses
  (`μ, φ, κ > 0` pointwise, `0 < α < 1`, `0 < A`, `0 < δ < 1`, `0 ≤ lam < 1`,
  `0 < β < 1`, finitely many types, at least one present) there is exactly one
  tuple `(K, L, w, r, γ, ℓ, x, m)` stationary at `s*`, paying dividends as
  non-labour income, with hours chosen on that income and
  `β (1 - δ + r) = 1`. Existence is Stage 1107 cited by name; uniqueness is
  new: rent pinned by `stationary_rent`, issuance rate by `gamma_star`,
  shares by the unique many-saver fixed point, ratio by `ratio_eq_ks`, wage
  as a per-worker price, labour as the unique `labour_fixed` point once
  dividends are written `θ_i L`, then capital, dividends and hours follow.
  Stated as existence plus a uniqueness clause over competing tuples, rather
  than nested `∃!`, so it destructures directly.
- `household_optimal` — each type's constant plan (keep holdings
  `x_i K / μ_i`, work `ℓ_i` hours) is optimal among all no-borrowing plans
  with the same starting holdings at prices `(1 - δ + r, w)`, in the exact
  utility-limit form of Stage 1106 `constant_plan_optimal`, with the hours
  identified through `hoursAt_eq`.
- `resources` — weighted consumption plus replacement exhausts output:
  `∑ i, μ_i (m_i + w ℓ_i) + δ K = Y`. Dividend income aggregates to
  `(r - δ) K` by the simplex, wage income to `w L` by labour clearing, and
  Stage 1106 `aggregate_consumption` with exact replacement closes it.
- `saving_share_unique` — no saving share other than `s*` is consistent with
  household choice at a stationary state: a stationary state at share `s > 0`
  satisfying the Euler condition has `s = s*` (Stage 1106 `saving_pinned`).

- `equilibrium_exists_unique_witness` is a concrete two-type instance.
  Masses are `![1, 1]`. Leisure and issuance weights are `![1, 2]`.
  Also `A = 2`, `alpha = 1 / 2`, `delta = 1 / 4`, `lam = 1 / 2`, `beta = 1 / 2`.
  Every hypothesis holds. The full existence and uniqueness conclusion holds.
- `equilibrium_exists_unique_NEGATIVE_hβ1` keeps the same primitives.
  It sets `beta = 2`. Every other hypothesis holds. No stationary tuple meets
  the Euler condition. That condition forces a negative rent. A stationary
  rent is positive.

## Supplied versus derived

Supplied: `A, α, δ, β`; type masses `μ`, leisure weights `φ`, issuance
weights `κ` and pro-rata fraction `lam`. Derived: the saving share `s*`, the
capital-labour ratio, `K, L, w, r, γ`, shares `x`, dividends `m`, hours `ℓ`,
aggregate consumption, and optimality of every household's constant plan.

## Built on

Stage 1107 (`dividend_equilibrium`, `labour_fixed`, `supply`), Stage 1106
(`saving_pinned`, `constant_plan_optimal`, `aggregate_consumption`,
`stationary_rent`, `hoursAt`), Stage 1015 (`IsStationary`, `gamma_star`,
`gamma_eq`, `invest_stationary`), Stage 1008 (`ks`, `psi_ks`,
`psi_pos_of_lt`, `psi_neg_of_gt`), Stage 1005 (`prices_per_worker`,
`prices_pos`), Stage 985 (`exists_unique_fixed`, assembling Stages 968–969). Nothing from those
stages is re-proved; the new content is `ratio_eq_ks`, the uniqueness
assembly, and the packaging.

## Not claimed

Anything along a transition: saving and hours off the stationary state are
not derived here. The origin of the ownership split is not derived — it is
the issuance fixed point of the supplied `κ, lam`, unique given them, not
spread by saving alone (contrast Stages 1129–1130, where saving never spreads
ownership; the boundary results are milestone A2). A single patience `β` is
assumed throughout; unequal patience is open and belongs to Wave 4. The
full-depreciation case `δ = 1` has no instance of this structure
(`γ = δ / (1 - δ)` diverges); that boundary is the separate fixed-labour
equilibrium of Stage 1131, sharing only the saving-rule identity
`sstar α β 1 = α β`. No compute sector is present: this is the
household–production baseline the later compute stages must reproduce when
compute is switched off, not the complete reproducing economy.
