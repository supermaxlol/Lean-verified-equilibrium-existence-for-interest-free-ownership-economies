# Stage 1177 — Household saving under partial depreciation

Module: `formal/PartialDepreciationHouseholdSaving.lean`
Namespace: `PartialDepreciationHouseholdSaving`
Status: **PARTIAL**

Wave 4 opens by removing Stage 1130's full-depreciation restriction.
Goods output is Stage 1167's compute-augmented `Y A α γ K L C`, capital
earns the gross return `1 - δ + rentC A α γ K L C` with `δ ∈ (0, 1)`,
and the household saving share becomes a derived, state-dependent
policy instead of the constant `α * β`. Timing follows Stage 1117:
wealth at the start of the date, consumption `(1 - β)` of wealth, the
saved part earning the dated return. Stage 1116 indexes the same
return one date later; the shift is made explicit in
`wealth_eq_polW` rather than hidden.

**Supplied:** `A α β γ δ`, labour and compute paths `L C`, initial
wealth. **Derived:** return path, policy wealth/consumption paths,
saving share path, stationary share.

## Results

- `grossReturn`, `grossReturn_pos`: dated gross return with the
  compute-augmented rent inside it.
- `policyWealth`, `policyCons`, `euler_partial`: log policy path and
  Euler equation `con (t + 1) = β * R t * con t`.
- `wealth_eq_polW`, `policy_optimal_partial`: the policy is Stage
  1116's `polW`/`polC` for the shifted return path, and no feasible
  plan beats it when both discounted utilities converge
  (`policy_optimal` cited, named arguments supplied).
- `saving_share_partial`: net investment is the share
  `α * β - (1 - β) * (1 - δ) * K / Y` of compute-augmented output
  (Stage 1117 `rule_iff` + Stage 1167 `factor_shares`).
- `policy_not_constant` (headline): a constant share agrees with the
  policy at two dates only if `K / Y` is the same at both (Stage 1117
  `constant_share_negative` extended to compute-augmented output).
  Along a transition with `K / Y` moving, the optimal share moves.
- `stationary_share`: share equals Stage 1106's pinned `sstar`
  exactly at `K / Y = sstar / δ`, which is also exactly where the
  stationary Euler equation `β * R = 1` holds.
- `full_depreciation_recovers_1130`: at `δ = 1`, `γ = 0`, `L = C = 1`
  the policy path is Stage 1130's `Kp`, saving `α * β` of output
  (`law` cited).
- `saving_funds_replacement`: stationary saving plus retained cash
  funds goods replacement `δ * K` and the compute replacement bill
  exactly when the bill fits what remains after goods replacement
  (Stage 1173 `replacement_funded_iff`).
- `fixed_share_suboptimal` (NEGATIVE): any fixed share different from
  the policy share violates the saving rule by the signed margin
  `(s - share) * Y`; the full-depreciation share `α * β` over-saves
  whenever `δ < 1`, because part of the stock survives.
- `policy_not_constant_witness`: headline applied by name at
  `A = 1, α = 1/2, γ = 1/4, β = δ = 1/2`, constant share `s = 0`, at
  the distinct states `(1, 1, 1)` and `(2, 2, 2)`, where the saving
  rule holds at both and the capital-output ratios agree.
- `policy_not_constant_negative_full_depreciation` (NEGATIVE):
  dropping `hδ1 : δ < 1` to `δ = 1` (other headline hypotheses
  retained), the constant share `s = α * β = 1/4` satisfies the saving
  rule at `(1, 1, 1)` and `(4, 1, 1)` while the capital-output ratios
  are `1` and `2`: the headline conclusion fails.

## Not claimed

Labour and compute paths supplied, not chosen (Stages 1179, 1174).
Workers' saving and unequal patience are Stages 1180–1181; CRRA
curvature is Stage 1178; joint clearing of the saving policy against
firm investment is Stage 1184. The household lives on returns, as in
Stage 1117. Wealth positivity along the policy path is a hypothesis
of `policy_optimal_partial`/`saving_share_partial`, not derived here.

## Verification

The witness/NEGATIVE pair above was added in a backfill round that
did not compile locally; CI is the verdict for it. Named arguments
are supplied explicitly on citations with section-implicit parameters
(`rule_iff`, `constant_share_negative`, `share_eq_sstar_iff`,
`policy_optimal`, `Kp_pos`, `law`, `replacement_funded_iff`). The
module carries 12 qualified `#print axioms` lines (10 pre-existing
theorems plus the added pair); manifest and axiom-log entries follow
CI confirmation.
