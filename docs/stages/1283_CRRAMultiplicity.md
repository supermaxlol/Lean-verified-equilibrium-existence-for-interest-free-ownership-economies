# Stage 1283: CRRA multiplicity — uniqueness fails for σ > 1

**Label: PARTIAL** (exhibit class). Module: `formal/CRRAMultiplicity.lean`
(draft at `drafts/1283/`). Milestone 6 boundary stage; depends on
1278, 1245, 1178.

## What is proved

Exhibit economy: one compute market, price `p`, two types, common
curvature `σ = 2`, taste `θ = 1/2`; type A income `1/2`, type B owns
2 units of compute (income `2p`); supply `3/2`. Aggregate demand uses
Stage 1178's derived share, `√p/(1+√p)` at these parameters
(`share_two_half`).

- `clearing_iff`: at positive prices excess demand vanishes exactly
  at `p = 16 − 6√7` and `p = 16 + 6√7` (with `t = √p`, clearing is
  `t² − 6t + 2 = 0`).
- `multiplicity_exhibit` (main NEGATIVE): two distinct positive
  clearing prices; state-price vectors `(1/(1+p), p/(1+p))` distinct,
  inside Stage 1278's truncated domain at floor `1/50`, floor binding
  at neither. Price/aggregate multiplicity, stronger than Stage
  1245's split multiplicity; not an identification fibre.
- `sigma_threshold`: Stage 1178 share sign cited (rising in price for
  `σ > 1`, invariant at `σ = 1`); exhibit excess-demand sign pattern
  `+ − +` at `p = 1/16, 1, 16`, hence non-monotone. No general
  threshold theorem beyond the exhibit class.
- `uniqueness_regression`: `σ = 1` share invariance retained; Stage
  1245 aggregates-unique package retained unchanged (different
  object, no contradiction).
- `multiplicity_not_identification_failure` (NEGATIVE): both prices
  identified at identity observables (Stage 1245 `IdentifiedSet`
  singleton).
- `selection_not_canonical` (NEGATIVE): no unique clearing price;
  selection needs data beyond clearing. Welfare ranking open.
- `multiplicity_witness` (non-vacuity): Stage 1278 witness economy
  valid (cited `crra_witness`), both exhibit prices strictly inside
  the truncated domain.

## Supplied vs derived

Supplied: exhibit parameters (`σ = 2`, `θ = 1/2`, incomes, supply,
floor `1/50`). Derived: share closed form, both clearing prices and
their exhaustiveness, sign pattern, domain membership, boundaries.
General `σ > 1` enters only via the Stage 1178 sign lemma.

## Not claimed

General multiplicity for all `σ > 1` economies; uniqueness for
`σ ≤ 1` in this class; welfare ranking/selection; multiplicity in
the full Stage 1279 derived-context economy. `CRRAUnique` scope
checked (ownership-form uniqueness lineage), not imported.

## Verification

Citations grep-verified in `formal/`: `share`, `denom`,
`compute_share_price_response` (1178); `StatePriceDomain`,
`witnessEconomy`, `crra_witness`, `Valid` (1278); `IdentifiedSet`
(1245). Not compiled locally; CI is first compiler. Risks:
`field_simp` closings in `share_two_half`/`clearing_iff`;
`StatePriceDomain` anonymous-constructor shape (matched to
`crra_witness` proof form); `fin_cases` matrix-entry reduction in
`statePrices` coordinates; `div_lt_div_iff₀` form. Manifest/axiom
entries follow CI confirmation.
