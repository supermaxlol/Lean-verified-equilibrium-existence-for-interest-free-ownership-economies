# Milestone A2 — StationaryDividendBoundaries

File: `formal/StationaryDividendBoundaries.lean` (4 audited declarations;
imports `StationaryDividendEquilibrium`, `EndogenousStationaryGE`,
`OwnerWeights`).

Status: **PARTIAL** — boundaries of the milestone A1 equilibrium proved; one
item is a cited exclusion plus an explicitly open question. Draft not yet
compiled; CI/integration build is the first check.

## Results

- `no_wage_only_type` (NEGATIVE): every type's share is above the positive
  issuance floor `cc I γ lam / (1 + γ)` at `γ = δ / (1 - δ) > 0`
  (`fixed_floor`, `cc_pos`), hence every dividend `m i > 0` when `r > δ`. The
  wage-only type is excluded by the issuance rule, not by choice. Contrast
  Stages 1129/1130, where saving alone never spreads ownership
  (`share_frozen`, `worker_owns_nothing`); the models are not merged.
- `idle_type_possible` (boundary): at equilibrium prices `ℓ i = 0` iff
  `w ≤ φ i * m i`, and `0 < ℓ i` iff `φ i * m i < w` (`lopt_corner`,
  `lopt_interior`, interior formula `lstar`). Dividend income can price a type
  out of work; aggregate labour `L > 0` still holds. Stated at equilibrium
  prices, not deep parameters (contrast Stages 976/978 `works_iff`).
- `full_depreciation_boundary`: `sstar α β 1 = α * β` (Stage 1131
  `matches_capstone`, cited), and `γ = δ / (1 - δ)` is unbounded as `δ → 1`
  (elementary form: every `M` is exceeded at some `δ ∈ (0, 1)`), so the A1
  equilibrium has no `δ = 1` instance in this structure. Full depreciation is
  Stage 1131's fixed-labour equilibrium; complementary boundaries of one
  saving rule, not one theorem.
- `unequal_patience_excluded` (NEGATIVE): A1 has a single `β`. In the
  full-sale ownership dynamics a more-patient-than-average owner strictly
  gains share (Stage 1122 `patient_grows`, cited), so no interior stationary
  division survives there. Unequal patience inside this structure is open and
  belongs to Wave 4 (Stage 1181).

## Supplied vs derived

Supplied: as in A1 (`A, α, δ, β, μ, φ, κ, lam`). Derived: share floor and
positive dividends, idle/working threshold, the two exclusions. `lam, κ`
remain supplied; issuance-spread ownership is not derived from household
choice.

## Not claimed

Transition, compute sector, unequal patience within this structure, a `δ = 1`
instance of A1.
