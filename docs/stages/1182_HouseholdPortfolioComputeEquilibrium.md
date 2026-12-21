# Stage 1182 — Household portfolio allocation between goods capital and compute claims

Module: `formal/HouseholdPortfolioComputeEquilibrium.lean`
Namespace: `HouseholdPortfolioComputeEquilibrium`
Status: **PARTIAL**

Stage 1173 proved the funding identity but supplied the allocation of
saving between goods capital and compute claims; Stage 1176 kept it
supplied. This stage derives the allocation margin for one date. Goods
capital earns Stage 1177's gross return `1 - δ + rentC A α γ K L C`;
compute claims earn `1 - δc + p / q`, gross receipts per unit claim
book value. The yield is gross so depreciation is deducted once:
Stage 1126's cash flow already subtracts the replacement reserve, and
`compute_return_eq` equates the compute return to one plus that
after-reserve cash flow per claim value.

**Supplied:** claim prices `p, q` (claim-market clearing is Stage
1207), state `(K, L, C)`, depreciation rates, total funds, ownership
shares as a simplex (Stage 1181 dynamics not imported). **Derived:**
return equalisation, corners, funded split, stationary replacement
split.

## Results

- `computeReturn`, `portfolioValue`, `compute_return_eq`: compute
  gross return, split value, and the no-double-counting bridge to
  Stage 1126 `owner_return`.
- `portfolio_optimal` (headline): an interior allocation is optimal
  iff `1 - δ + rentC A α γ K L C = 1 - δc + p / q`.
- `euler_portfolio`: at equalised returns, Stage 1177 Euler growth
  holds with the compute return (`euler_partial` cited).
- `corner_characterisation`: a dominating return gives the unique
  corner; under a replacement floor on the dominated stock the
  optimum is replacement-only there.
- `allocation_derived`: an interior Stage 1173 funded split forces
  return equalisation, exhausts saving plus retained, shares sum to
  one — and every feasible split is then optimal, so returns alone
  do not pin the split; funding and replacement requirements do.
- `payout_shrinks_compute_allocation`: distributions crowd out the
  compute allocation one for one (Stage 1173
  `distribution_crowds_out`).
- `claims_reconcile_portfolio`: holdings sum to register book value
  (Stage 1148 `claims_reconcile`), dividends split by the same
  shares (Stage 1144 `dividends_by_share`).
- `stationary_portfolio`: exact replacement of both stocks funded
  from saving plus retained exactly, explicit shares, dated
  replacement fundability (Stage 1173 `replacement_funded_iff`),
  full-cost pricing condition (Stage 1163
  `replacement_funded_in_long_run`). Conditional on the stationary
  allocations; existence is Stage 1184.
- `supplied_allocation_suboptimal` (NEGATIVE): fixed share
  `s ∈ (0, 1)` is strictly suboptimal whenever returns differ; loss
  is return gap times misallocated saving, signed both ways.

- `portfolio_optimal_witness`: headline applied by name at
  `A = K = L = C = 1`, `α = 1 / 4`, `γ = 1 / 2`, `δ = δc = 1 / 4`,
  `p = 1 / 4`, `q = 1`, funds `2`; both returns equal `1` and both
  sides of the iff are inhabited.
- `portfolio_optimal_NEGATIVE_dropping_hF` (NEGATIVE): same equalised
  returns with funds `0`; only `hF` fails and the iff fails.

## Not claimed

Claim price formation (Stage 1207), risk (Wave 5), borrowing
constraints (Stage 1183), stationary existence (Stage 1184),
share dynamics (Stage 1181). Linear deterministic returns: interior
optima exist only at exact equalisation, which is the honest
content of the stage, not a defect to hide.

## Verification

Integrated in v2.31, compiled in the library; CI compiles the integrated library. Named arguments
supplied explicitly on citations with section-implicit parameters
(`owner_return`, `distribution_crowds_out`, `claims_reconcile`,
`dividends_by_share`, `replacement_funded_iff`,
`replacement_funded_in_long_run`). Manifest, lakefile and axiom-log
entries follow CI confirmation.

Backfill witness/NEGATIVE added in this pass, not compiled locally; CI is the verdict. Audited `#print axioms` count for this module: 11 → 13. Status remains PARTIAL.
