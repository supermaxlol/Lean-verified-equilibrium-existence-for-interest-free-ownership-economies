# Stage 1212: OptimalComputeRetentionPayout

**Status: PARTIAL.** Policy optimisation given receipts, a supplied
target fund and a supplied objective. Receipts endogeneity through
investment funding clearing is Stage 1209, the issue price at which
subscription substitutes for retention is Stage 1208, and governance of
the retention rule across dates is Wave 9.

## What this stage does

Through Stage 1207 subscriptions clear and retained cash enters the
Stage 1173 funding identity as a derived term, but the retention/payout
margin itself was supplied. This stage optimises it: how much of compute
receipts to retain for replacement and growth against paying owners, who
consume the payout.

Channel discipline (wave rule 1): retained cash never leaves the firm.
It is not a subscription (new cash from households, Stage 1207), not a
secondary trade (cash between households, Stage 1213), and not a capital
call (Stage 1211). Retention and subscription substitute in funds and
differ in ownership incidence; both halves are proved. No debt
instrument and no interest payment appears: retention is owners leaving
their own cash in the enterprise.

The abstract fund is `SustainablePayout` (inflow `I`, claims share `κ`,
payout share `ρ = 1 - r` at retention rate `r`, steady fund
`I / (κ + ρ (1 - κ))`). On compute receipts the target `T` is the
reserve stock held against replacement (Stages 1150, 1199); the
reserve-first rule of Stage B3 bounds feasible payouts by free cash
before any optimum is reached.

## Results

- `optimal_retention_exists`: an optimal `RetentionPolicy` exists: the
  least retention holding target fund `T` (payout share
  `SustainablePayout.best κ I T`), paying the most among target-meeting
  policies, uniquely; retention below it misses the target. Interior
  margin condition: Stage 1182 `portfolio_optimal`: an interior funded
  split is optimal exactly at goods/compute gross-return equalisation,
  so marginal consumption value of payout equals marginal value of
  funded replacement at an interior optimum.
- `reserve_first_constrains`: feasible distributions bounded by free
  cash after the reserve earmarking, split by shares, later bills
  affordable (Stage B3 `distributions_only_free`); `topUp` earmarks no
  more than free cash or the uncovered obligation (`topUp_bounds`);
  under `ReserveFirst` the reserve is earmarked exactly required
  replacement spend, capex equals it, no finance in; paying the whole
  operating surplus out while capex recurs unfunds the path
  (`payout_before_reserve_unfunds`). The constraint binds before the
  optimum in shortfall states.
- `payout_crowds_investment`: distributions up by `Δ` lower retained
  cash and funded compute investment by exactly `Δ` (Stage 1173
  `distribution_crowds_out`, Stage 1182
  `payout_shrinks_compute_allocation`). Substitution incidence: the
  same money as subscription raises Stage 1207 `subscribed` funds
  one-for-one, post shares sum to one, and a non-subscribing owner ends
  with zero post share (`post_subscription_shares`): subscription
  dilutes non-subscribers, retention preserves shares.
- `sustainable_payout_path`: steady fund is the unique fixed point of
  the fund recursion (`fund_unique`); path converges from any opening
  balance (`path_tendsto`) with exact geometric gap (`path_gap`);
  trichotomy against the sustainable share: below it fund exceeds
  target (`fund_anti`), at it target met with maximal payout, above it
  fund misses target.
- `median_vs_optimal`: weighted-median ideal retention `rmed` in
  `[0, 1]`, undefeated under single-peaked preferences
  (`rmed_undefeated`); signed gap: all ideal rates at or below a bound
  puts the median at or below it, all at or above a bound with positive
  total weight puts the median at or above it. Unanimity: every
  positive-share owner ranks the optimal payout strictly first
  (`SustainablePayout.unanimous`). Growth-maximal retention is not
  chosen (`PayoutVote.growth_not_chosen`). Vote weight follows shares:
  patience concentration moves weight to the most patient owner
  (Stage 1181 `patient_concentration`). Dynamics stated; rule
  governance deferred to Wave 9.
- `retention_reserve_joint`: jointly optimal pair: reserve stock
  minimises holding plus expected-shortfall cost
  (`optimal_reserve_exists`) at the quantile bracket (`quantile_rule`:
  tail mass beyond the optimum at most holding cost, at least it below);
  retention funds the top-up flow bounded by the uncovered obligation;
  flow retention rate feasible exactly when the obsolescence bound is
  below yield, obsolescence component inside required replacement
  (`obsolescence_reserve_leg`): stock-reserve condition in flow form.
- `full_payout_unfunds_replacement` (NEGATIVE): retention rate zero:
  distributing the whole operating surplus while replacement capex of
  at least `c > 0` recurs drives cash down by at least `c` per date,
  breaks solvency in finite time, buffer need is the full replacement
  every cycle, and with nothing bought the Stage 1150 shortfall
  exhausts capacity below any level
  (`persistent_shortfall_exhausts_capacity`). Distribution policy can
  liquidate the enterprise slowly while every payout looks like income.
- `retention_not_rescue` (NEGATIVE): no retention rate at most one
  funds persistent negative net cash flow: retained inflow is at most
  receipts, and if required replacement spend exceeds even
  full-retention receipts by a floor every date, every finite reserve
  is exhausted in finite time
  (`reserve_cannot_fund_persistent_shortfall`). Retention reallocates
  receipts across dates; it does not create them.

- Backfill witness/NEGATIVE (added in this round, not compiled here;
  CI confirmation pending): `optimal_retention_exists_witness` applies
  `optimal_retention_exists` by name at `κ = 1 / 2`, `I = 4`, `T = 4`
  with all five hypotheses checked;
  `optimal_retention_exists_NEGATIVE_dropping_hTI` drops the named
  hypothesis `hTI : T * κ ≤ I` in the same model with `T = 12`, where
  `best (1 / 2) 4 12 = -1 / 3` is no retention policy's payout share.
  Status stays PARTIAL; no label upgrade. 13 declarations, each with
  `#print axioms`.

## Supplied versus derived

Supplied: objective (welfare target `T` against median-owner vote),
receipts process behind inflow `I`, reserve target, claims share `κ`,
ideal retention rates and vote weights, loss law and holding cost for
the reserve leg. Derived: optimal retention rate and uniqueness,
reserve-first feasibility bound, one-for-one crowding, sustainable
path and trichotomy, signed median gap, joint reserve/retention pair,
both NEGATIVE boundaries.

## Imports

`SustainablePayout`, `EscReplacementAndDistribution` (Stage B3),
`FirmComputeInvestmentFunding` (1173),
`HouseholdPortfolioComputeEquilibrium` (1182),
`ComputeReserveOptimization` (1199), `ComputeReplacementPolicy`
(1150), `ComputeTechnologyMarkovShocks` (for the obsolescence leg
statement), `RetentionVote`, `PayoutVote`,
`UnequalPatienceComputeGE` (1181), `EndogenousComputeSubscriptions`
(1207). All section-implicit citations supply named arguments.

## Design corrections

- Design theorem 1's "interior optimum equates marginal consumption
  value to marginal funded-replacement value" is stated in its proved
  form, Stage 1182 return equalisation (`portfolio_optimal`), as a
  conjunct of `optimal_retention_exists`; no separate marginal-utility
  objective over the retention rate is introduced, since none exists in
  the base to cite.
- Design theorem 4's "payout above sustainable drains the fund in
  finite time, below accumulates" is stated as the exact trichotomy
  against target plus the geometric gap and convergence; finite-time
  insolvency from over-payout is the Stage B3 result, stated in
  `reserve_first_constrains` and the first NEGATIVE, where the dated
  budget lines exist to support it. The abstract fund path converges
  to a positive steady fund at any payout share at most one, so a
  finite-time drain claim there would be false.
- Design theorem 5's "concentration moves chosen retention toward the
  patient optimum" is stated as the proved weight dynamics
  (`patient_concentration`: most patient share tends to one, others to
  zero) plus the signed median bound; the voted-retention path itself
  (`RetentionVote.voted_path`, master-loop form) is not restated, and
  rule governance remains Wave 9 as designed.
- `RetentionPolicy` carries only the rate and its range; feasibility
  (reserve-first, replacement funded) is a proved constraint on
  distributions in `reserve_first_constrains`, not a structure field,
  matching how Stage B3 states `ReserveFirst` as a predicate on budget
  lines.

## Limits

Receipts and inflow are given, not cleared against investment
funding (1209) or priced at issue (1208); the welfare objective is a
target fund, not a household utility aggregator; median-vote results
are one-date, with cross-date rule governance in Wave 9; reserve
optimality is expected-cost under a supplied law, and the Stage 1199
boundary stands: the expected-cost optimum is not pathwise solvent.
No claim about any real enterprise.
