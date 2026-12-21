# Stage 456: how distribution rules change future resources through reinvestment

Status: PROVED

File: [`formal/ReinvestmentRules.lean`](../../formal/ReinvestmentRules.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Setup
- A total payout `T` is split as `d`, with `Σ d = T`.
- Household `i` reinvests a fraction `ρ_i` of its payout at gross output `g_i`. Its reinvestment productivity is `m_i = ρ_i g_i`.
- Next-period productive resources are `Σ m_i d_i`.

## Results
- `common_neutral`: if every household has the same productivity, every full-payout rule gives the same future resources. The rule is then purely distributional (see 450).
- `next_le_max`, `max_attains`: future resources are at most `T · max m`. That bound is reached by paying everything to the most productive reinvestor, so maximising future resources alone favours concentration.
- `pro_rata_minus_equal` (exact): `next(pro rata) − next(equal) = T · Σ (x_i − 1/n) m_i`. Pro rata gives more future resources exactly when ownership shares line up with reinvestment productivity.
- `tradeoff_example`: shares (3/4, 1/4), productivities (2, 1), `T = 4`.
  - Pro rata gives future resources of 7; equal split gives 6.
  - Equal split gives higher log welfare at the same date.
  - A rule that raises future resources can lower current welfare, so choosing between them is a normative and empirical question.

## Open
- Productivities that respond to the rule.
- Welfare over infinitely many cycles with this feedback.

Four tests: `next_le_max_witness` applies `next_le_max` and `max_attains` at productivities `(2,1)`, payout `(3,1)`, total `4`: next resources are `7`, below the attained maximum `8`. `next_le_max_NEGATIVE` keeps that model and drops the named hypothesis `hM` (`∀ i, m i ≤ M`) with `M=1`, where `7 > 4`. Composition: the pro-rata/equal rules compared in `tradeoff_example` are stage 432's rules from `GovernanceWelfare`. Hollow: `7` and `8` are computed, so the bound is not a supplied field.
