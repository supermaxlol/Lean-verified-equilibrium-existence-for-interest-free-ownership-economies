# Stage 1386: Competitive ownership-finance equilibrium

**Status: PARTIAL.** Roadmap 1367–1416, Milestone 14
(1382–1386), capstone: competition among intermediaries
and financing instruments for real savings and productive
opportunities — when ownership-based financing is viable,
competitive, efficient or inferior, with no assumption
one contract is optimal everywhere. Landed base: entry
lowering price and possibly causing exit
(`ComputeOperatorEntryExit.entry_lowers_price`,
`entry_can_cause_exit`, `hysteresis_band`, Stage 1157),
subscriptions bounded by backing saving
(`EndogenousComputeSubscriptions.subscriptions_cannot_exceed_saving`,
Stage 1207), corner portfolio allocation
(`HouseholdPortfolioComputeEquilibrium.corner_characterisation`)
— all grep-verified in `formal/`, cited whole with named
arguments in `cited_competition_legs_beside_headline`. Stages 1158–1163,
1208–1216, 1166 and the 1351 draft prose-cited only.
stage integrated in v2.32 only; integrated in v2.32. Neighbouring stages 1382–1385 prose-cited only,
not imported; joined in the headline tuple by theme
(contract family, screening/monitoring cost, effort/
enforcement cost, intermediation/reserve).

## Model

`CompetitiveMarket`: finite savings pool S, project return
rate, gross ownership/fixed return rates, instrument fees,
real costs (ownership screening/monitoring/enforcement;
fixed administration), default loss, entry cost F,
marginal intermediation cost, reserve rate, outside return,
ownership share σ, project payoff, capital need K.
Allocation α = pool share in ownership; n = intermediary
count (real-valued). Excess (f−unitCost)S−nF; zero-profit
fee unitCost+nF/S; zero-profit count (f−unitCost)S/F.

## Results

- `allocation_exhaustion_and_crowding`: feasible α places
  non-negative amounts exhausting S; raising α by δ moves
  exactly δS from fixed to ownership. One-for-one crowding.
- `saver_returns_and_portfolio`: net = gross − fee;
  portfolio = weighted average, between net returns,
  rising in α iff ownership net dominates.
- `fee_and_share_competition`: fee above/below zero-profit
  fee ⇒ excess positive/negative; undercutting toward the
  boundary pays savers more while still profiting; larger
  σ pays savers more, residual less, exhausting payoff;
  share increase = fee cut of Δσ·payoff.
- `free_entry_zero_profit`: zero-profit fee earns zero
  excess; excess strictly falls with entry; unique
  positive zero-profit count at fee above marginal cost,
  excess signed either side. Point boundary, not a band.
- `equilibrium_existence_uniqueness_restricted`: equilibrium
  (feasible α, saver-optimal portfolio, zero excess) exists
  at any fee above marginal cost; count unique; allocation
  at the dominant instrument's corner.
- `efficiency_regions_both_ways`: ownership surplus −
  fixed surplus = fixedCost+defaultLoss−ownershipCost;
  ownership strictly better iff cost below that sum,
  strictly worse iff above; both regions inhabited
  explicitly (witness 17/100 vs 3/20; inferior 3/20 vs
  19/100).
- `welfare_corner_and_ties`: welfare linear in α, corner
  maximum at the efficient instrument; interior optimum
  forces equal surpluses, then all α equal welfare.
- `viability_conditions`: viable iff fee ≤ gross −
  outside (ceiling) and σ ≥ K(1+outside)/payoff (floor).
- `crowding_out_projects`: projects = allocation/K;
  α↑ funds more ownership, fewer fixed projects; total
  S/K; demand above S leaves positive shortfall.
- `reserve_under_competition`: requirement reserveRate·S;
  excess covers it iff fee ≥ unitCost+(nF+requirement)/S.
- `competitive_ownership_finance_equilibrium` (headline):
  exhaustion + crowding, share/residual exhaustion,
  equilibrium with unique count and corner, efficiency
  sign both ways, viability ceiling/floor, reserve
  unfunded at equilibrium.

## NEGATIVE

- `no_general_ranking_NEGATIVE`: neither ∀-market ranking
  holds — inferior market refutes ownership ≥ fixed,
  witness refutes ownership ≤ fixed. Ranking is a
  parameter region, not a label theorem.
- `competition_dissipates_reserve_NEGATIVE`: at zero-profit
  fee / any equilibrium excess = 0, so positive reserve
  requirement is unfunded by its whole amount unless
  priced into the fee above the boundary.
- `entry_destroys_incumbent_NEGATIVE`: excess positive
  below, negative above zero-profit count — entry past
  the boundary destroys incumbent viability (1157 form);
  tied net returns ⇒ every α saver-optimal, mix unpinned
  (tie market: both nets 11/100, portfolio 11/100 at
  α = 0, 1/2, 1).

## Witness (concrete)

S=1000, project return 1/5, returns 3/25 and 2/25, fees
1/100 and 1/200, costs 3/100 and 1/100, default loss 1/25,
F=1, marginal cost 1/200, reserve rate 1/200, outside
1/20, σ=1/4, payoff 560, K=100. Nets 11/100 and 3/40;
α=3/5 places 600/400, portfolio 12/125, projects 6/4 of
10; surpluses 17/100 vs 3/20; welfare 162 interior, 170/
150 corners; inferior welfare corners 150/190; zero-profit
count 5 at fee 1/100, excess 1 at n=4, −1 at n=6; reserve
requirement 5, shortfall 5 at boundary, reserve-funding
fee 3/200 with excess 5; share payoff 140, residual 420,
capital grown 105, share floor 3/16. 46 conjuncts,
headline hypotheses discharged in statement.

## Supplied vs derived

| Supplied | Derived |
| --- | --- |
| Pool S, return rates, fees | Exhaustion, one-for-one crowding |
| Real costs, default loss | Both efficiency regions, welfare corners |
| Entry/marginal costs, reserve rate | Zero-profit boundary, unique count |
| Outside return, σ, payoff, K | Viability ceiling/floor, project crowding |
| Landed entry/subscription/corner legs | Equilibrium existence, reserve dissipation |

## Built on / not claimed / honest gaps

Built on `ComputeOperatorEntryExit`,
`EndogenousComputeSubscriptions`,
`HouseholdPortfolioComputeEquilibrium` (landed,
grep-verified), cited as proved there. Not claimed /
gaps: neither instrument optimal/fair/preferable in
general (NEGATIVE proves no ranking in this class);
zero-profit fee is an accounting boundary, not a fee
prediction; efficiency is surplus per unit at supplied
costs, not risk-averse or distribution-weighted welfare;
heterogeneous intermediaries/savers and curvature-driven
interior portfolios; integer entry and hysteresis (1157);
strategic fee-setting/differentiation; screening
technology (1383), effort response to σ (1384), pooling/
reserve dynamics (1385); default/resolution beyond a loss
rate; correlated multi-project returns; join to landed
GE; no real-economy numbers.

CI risk: stage integrated, integrated in v2.32; integration
build + axiom harvest are first full compiler check with
landed imports. A local Mathlib-only stripped-copy check
(landed imports have no local oleans for these modules,
cited theorem removed for that check only) timed out at
570s in Mathlib loading with no verdict and no errors
emitted — no compile claim for the module as written. Main risks: `field_simp` division
identities (zero-profit fee/count, reserve fee, project
differences); `nlinarith` corner/tie contradictions;
`linear_combination` welfare-corner equalities;
`norm_num` witness (46 conjuncts, structure projections);
cited restatements matching sources exactly (especially
`subscriptions_cannot_exceed_saving`'s Funding legs and
`corner_characterisation`'s four corners, `hysteresis_band`
implicit arguments); import weight of
`EndogenousComputeSubscriptions`.
Audit: 1141 lines, 40 declarations, 40 qualified
`#print axioms`, fields one per line, clean token audit
(no sorry/admit, no lambda, no tool mentions).

Fix note. `headline_witness` applies `competitive_ownership_finance_equilibrium` at the witness market. `headline_NEGATIVE` drops positive reserve rate. Status stays PARTIAL. OPEN: entry with endogenous project supply.
Composition OPEN: `cited_competition_legs_beside_headline` states imported legs beside the headline. They are not used in the headline proof. Joining them at shared objects is OPEN. Status remains PARTIAL.

## Backfill audit (1385–1389 round)

Witness + NEGATIVE pair already present in formal, so no Lean
change and no separate `Witness1386` module: `headline_witness`
applies `competitive_ownership_finance_equilibrium` by name at
`witnessMarket` (fee `1 / 100`), and `headline_NEGATIVE` drops
the single named hypothesis `hR : 0 < m.reserveRate` on the
same model (`{ witnessMarket with reserveRate := -1 / 200 }`),
where the reserve requirement is no longer positive.
`witness_concrete` has 46 conjuncts (stale count 47 corrected
above). Count checked against formal: 1141 lines, 40
declarations, 40 qualified `#print axioms` lines, names
matching in order (stale audit count 1098/38/38 corrected
above). Label remains PARTIAL in formal and note (entry with
endogenous project supply and the cited-legs composition OPEN,
as above); not upgraded. Not compiled in this round —
note-only alignment; CI is the verdict.
