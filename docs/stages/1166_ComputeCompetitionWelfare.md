# Stage 1166 — Compute competition welfare

Module: `formal/ComputeCompetitionWelfare.lean`
Namespace: `ComputeCompetitionWelfare`
Status: **PARTIAL** (aligned to the formal header; no upgrade).
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them.

## Question

Wave 2 (1157–1165) added entry/exit, strategic withholding, rationing,
tied bottleneck rents, capacity investment and cycles, the long-run
industry equilibrium, demand growth against capacity, and vintage value
bounds, each against Stage 1155 clearing. What does competition do to
the accounts: where does spending go, which rents does entry dissipate,
what do withholding and rationing cost, and do dissipated rents still
fund replacement?

## Model

Spending-mode welfare (1133/1146): demand `D = M / p`, no invented
utility, no consumer-surplus integral. Spending splits into dispatch
(input) cost, scarcity premium over reference marginal cost `λ`, and
infra-marginal rent. Joint-import module: Wave 2 interfaces bound by
name, conclusions not conjoined.

Supplied: spending path, entry/salvage costs, rationing priorities and
class values, retained share of rents. Derived: decomposition, rent
bounds, withholding loss sign/size, rationing order, funding condition.

## Results (14 audited declarations)

- `rents_decompose`, `spending_decomposition`: `M t = dispatchCost +
  (p t - λ) * D t + ∑ j, (λ - c j t) * x j t` every date under 1155
  clearing, any reference `λ`.
- `entry_rent_bounds`, `entry_dissipates_rents`: active rent ≥
  amortised salvage, entrant rent ≤ amortised entry cost; costless
  entry caps entrant rent at zero; price = own cost means rent zero.
- `withholding_dwl_pos`: symmetric 1158 equilibrium serves strictly
  less than competitive quantity at price strictly above cost; premium
  on unserved units strictly positive.
- `markup_rent`: interior strategic rent is exactly `B * (x j)^2`.
- `rationing_welfare_order`: two classes, values `v 0 ≥ v 1`, priority
  rationing weakly dominates any same-total allocation; equality iff
  values equal or top class served identically.
- `tied_rents_in_decomposition`: threshold spending = dispatch cost +
  shared-input rent + capacity rent (1160); input rent ≤ total rent.
- `competition_funds_replacement_iff`: retained rents cover the
  growth-adjusted requirement `(δ + g) * K` (1164) exactly when the
  retained margin reaches it; at `p = c₀` with positive requirement
  they never do (1163).
- `scarcity_rent_survives_entry`: tied inputs earn total rent exactly
  `M` (1160); entry redistributes bottleneck rent, does not dissipate
  it. Vintage value stays in 1165 bounds (cited in module doc).
- `competition_not_viability` (NEGATIVE): zero rent every date with
  recurring replacement capex is compatible with finite-time
  insolvency, hence failure of 1156 viability at some horizon.

- `reversed_class_values_NEGATIVE` (NEGATIVE): dropping the
  class-value order `v 1 ≤ v 0` reverses the rationing order.
  Priority allocation is strictly worse at equal totals.
- `witness1166_rents_decompose` — concrete witness (two operators,
  costs `1` and `2`, dispatch `3` each, price `5`, reference
  marginal cost `3`, served total `6`) applying `rents_decompose`
  by name.
- `negative1166_dropping_hxD` (NEGATIVE) — dropping named hypothesis
  `hxD` (`∑ j, x j = D`): served total claimed as `10`, total rent
  `21` against premium plus infra-marginal rent `29`.

## Not claimed

Utility-based consumer surplus (Wave 4 households), many-class
rationing optimality (two classes proved), endogenous retained-share
choice, general existence. Wave 2 close; no release gate (next gate
v2.32 after 1176).

## Compile risks

Backfill witness/NEGATIVE not compiled; no CI verdict in evidence
for them. Likely fix-forward
points: `markup_equation` projection shape in `markup_rent`,
`PriorityAlloc` field projections in `rationing_welfare_order`,
`Viable` conjunction projection in `competition_not_viability`, unused
imports (`OperatorValueBounds`, `ComputeIndustryGE` cited in doc only),
and the `rw [hI]` iff closing in `competition_funds_replacement_iff`.
