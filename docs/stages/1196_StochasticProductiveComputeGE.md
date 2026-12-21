# Stage 1196: StochasticProductiveComputeGE

Wave 5 capstone and v2.33 gate stage. Assembly of Stages 1187–1195
into one structure, `StochasticComputeEconomy`, with the milestone C
acceptance table in restricted form, a worked two-state example,
degenerate regressions to Stage 1186 (deterministic) and Stage 1132
(full depreciation), and the bundled NEGATIVE boundaries.

**Status: PARTIAL** (per design). 1 structure + 11 theorems, each
theorem with qualified `#print axioms`; no sorry/admit.

## Imports

`ComputeDemandMarkovProcess` (1187), `ComputeTechnologyMarkovShocks`
(1188), `CorrelatedComputeShockLaw` (1189),
`StochasticComputeCapitalPolicy` (1190), `StochasticComputeDispatch`
(1191), `StochasticComputeSolvency` (1192),
`StochasticWorkerOwnerGEPartialDepreciation` (1193),
`ComputeIncomeRiskSharing` (1194),
`StationaryDistributionComputeGE` (1195),
`EndogenousReproducingEconomy` (1186), `StochasticOwnerWorkerGE`
(1132). Stage 1184's `Wave4Eq` enters inside Stage 1186.

Stage 1195 stationary aggregates are bound to the assembled economy
in `stationary_aggregates_of_assembled_economy`. The supplied law
field `econ.μ` is not shown to be that stationary law. That link is
OPEN. The joint kernel is also not linked to it.

Stage 1193 was verified from its integrated in `integrateds/1193/` (structure
`StochGE`, `clearing_every_history`, `saving_share_state_contingent`,
`worker_euler_statewise`, `precautionary_leg`,
`ownership_does_not_insure_wage_risk`,
`degenerate_and_independent_regression`); it must land before this
module is integrated.

## Structure

`StochasticComputeEconomy S ι J`: demand shocks (1187), technology
shocks (1188), joint kernel with stochasticity (1189, correlation
supplied), the Stage 1193 economy `ge` with consistency fields
`demand_eq`, `tech_eq`, a supplied law `μ`, cash path and
state cash with the linking hypothesis (1192), dispatch data with
merit-order optimality and bounds (1191), income/transfer with
balancedness (1194), taste share and price with positivity, and
path positivity for `K`, `L`, `C`. Solvency, sharing and stationary
legs are fields, per the design.

## Theorems, with quantifiers

1. `assembly_of_supplied_stochastic_parts`: existence by the explicit
   Stage 1193 policy construction (log households, partial
   depreciation, finite Markov shocks), not a fixed-point theorem:
   the assembly exists, dispatch is cost-minimal in every state
   (statewise), and solvency chains pathwise → stationary-law →
   in expectation (1192 `implication_chain`).
2. `acceptance_tests_stochastic`: milestone C acceptance table:
   factor-share exhaustion and compute bill on every history
   (pathwise, 1193 `clearing_every_history`); state-contingent saving
   share (pathwise, 1193); dispatch optimal statewise and in
   expectation (1191 `dispatch_optimal_statewise`); solvency chain
   with zero insolvent mass under law solvency (1192); stationary
   laws with mean demand (1187) and mean depreciation in `[0,1)`
   with positive mean productivity (1188) (stationary-law); balanced
   transfers conserve aggregate income statewise (1194
   `aggregate_risk_unshareable`).
3. `euler_and_precautionary_leg`: interior worker Euler equality
   state by state and hand-to-mouth optimality below the threshold
   (pathwise, 1193 `worker_euler_statewise`); precautionary sign at
   curvature `σ > 1` and log neutrality (in expectation, saving-share
   comparison only, 1193 `precautionary_leg` via 1190/1111).
   Curvature is written `σ`; `γ` is the compute exponent.
4. `boundaries_stochastic` (NEGATIVE bundle): ownership does not
   insure wage risk (1193, retained line); expected and law solvency
   do not imply pathwise solvency, insolvent mass `1/2` in the 1192
   example; mean demand does not clear statewise (1187
   `mean_demand_not_demand`); aggregate risk unshareable and linear
   equity not insurance (1194); flip kernel non-convergence (1041).
5. `worked_example_two_state`: explicit numbers continuing Stage
   1186's worked example (good output `16`, `Kc = 4`, `α = 1/2`,
   `γ = 1/4`, `θ = 1/4`). Kernel good→bad `1/4`, bad→good `1/2`;
   stationary law `(2/3, 1/3)` verified directly; mean output
   `40/3`; mean wage bill `10/3`; mean rent `20/3`; mean compute
   bill `10/3`; mean required replacement `7/3` vs bad-state
   requirement `3` (gap `2/3`); mean compute spending `10/3`; cash
   `(3, -1)`: expected solvency holds, law solvency fails, insolvent
   mass `1/3`. Exact rational arithmetic by unfolding/`norm_num`.
6. `regressions`: degenerate-kernel regression: constant
   productivity and history-independent paths collapse output to the
   deterministic Stage 1167 form on every history (1193
   `degenerate_and_independent_regression`), and Stage 1186's worked
   aggregates are recovered (`K = 8`, `C = 4`, `Kc = 4`,
   consumption `8`, saving + retained `6`); independent joint law
   recovers zero covariance and factorising means (1189); full
   depreciation `δ = 1` recovers saving share `α * β` (1193) and
   Stage 1132 `wage_risk`; log utility saving split is
   kernel-independent (1111 `log_neutral`, named arguments).
7. `welfare_leg`: shared (constant mean) consumption weakly beats
   unshared in expected concave welfare (1194 `convex_order_ranking`
   Jensen leg), equality for state-independent consumption. The
   design's "equality iff" is not claimed: the converse needs strict
   concavity and support hypotheses absent from Stage 1194.
8. `stationary_aggregates_of_assembled_economy` (composition):
   Stage 1195 `stationary_aggregates_exist` gives a stationary law
   for the assembled economy technology kernel. Mean rent, wage
   bill and compute bill exhaust mean output. Acceptance clearing
   holds on every history for the same economy.
9. `no_complete_stochastic_economy_claim` (NEGATIVE): each
   strengthening a complete claim would need fails in general:
   expected solvency with insolvent mass `1/2` (1192); mean demand
   not statewise clearing (1187); expected dispatch not feasible,
   cost `50` vs statewise `10` (1191); correlation not a hedge by
   default, expected shortfall `1/2` vs `1/4` at identical marginals
   (1189); flip kernel non-convergence (1041).

## Supplied vs derived

Supplied: everything shock-related (kernels, correlation, states,
state-contingent parameters), the Stage 1193 paths, leg data carried
as fields, and leg-specific plans/bounds. Derived: the assembly,
acceptance table, worked example, regressions. Nothing about the
shock law is derived except stationary laws/means from Stages
1187/1188/1195 (and 1041/1047/1110 inside them).

## Open items (named, not papered over)

- (i) General CRRA stochastic GE existence with production, workers
  and partial depreciation: Stage 1046's open item; home is Wave 10
  (Stage 1244), not Wave 5.
- (ii) Invariant law for capital `Kc` on ℝ: band tightness (1190)
  is not an invariant distribution; needs Feller/continuity
  machinery not in the repo.
- (iii) Almost-sure ruin/survival probabilities and SLLN frequencies
  for aggregates: no measure on histories is constructed in Wave 5.
- (iv) Insurance of wage risk by ownership: false, retained
  NEGATIVE (1132, 1193); insurance requires state-contingent
  instruments (1194; Wave 6 Stages 1197–1200).
- The supplied law field and joint kernel are not linked to the
  Stage 1195 stationary law. That link is OPEN.

## Design corrections

- Stage 1195 is imported. Its stationary aggregates are bound in
  `stationary_aggregates_of_assembled_economy`. The supplied law
  field link remains OPEN.
- `welfare_leg` equality is one direction only (state-independent ⇒
  equality); "iff" dropped, reason stated.
- Euler/precautionary acceptance items are a separate theorem
  (`euler_and_precautionary_leg`) rather than conjuncts of the
  acceptance table, because their hypothesis data (plans, bounds,
  CRRA hypotheses) cannot be carried as structure fields without
  bloating the assembly; the acceptance table covers clearing,
  saving share, dispatch, solvency, stationary means and sharing
  conservation.
- The structure carries `demand_eq`/`tech_eq` consistency fields
  because the design lists `demand`/`tech` alongside `ge`, which
  already contains them.

## Risks / not compiled

No local build attempted; CI compiles the integrated library, and Stage 1193
must land first. Likely fix-forward spots: (1) worked-example
`fin_cases`/`norm_num [Fin.sum_univ_two]` evaluation of `if s = 0`
on `Fin 2` literals, and the `LawSolvent` negation step;
(2) anonymous-constructor field order in
`assembly_of_supplied_stochastic_parts` (33 fields, checked by count);
(3) projection reduction `econ.c`/`econ.cash` in the existence
conclusion; (4) `obtain` flattening of Stage 1186
`worked_example_wave4` existential; (5) `welfare_leg` `show` beta
reduction and the two `Finset.sum_mul` rewrites; (6) let-bound
conclusion matching in `no_complete_stochastic_economy_claim`
against Stages 1191/1189 statements (binder names differ, should be
alpha-equivalent); (7) named-argument citations `wage_risk` (1132,
section variables `Z α β K0 h`) and `log_neutral` (1111 alias).
All citations were verified by grep against `formal/` (1187–1192,
1194, 1186, 1132) and the 1193 integrated. Manifest/lakefile/axiom-log
entries follow CI confirmation; v2.33 gate after this stage.

Witness status: `assembly_of_supplied_stochastic_parts_witness` now
applies the assembly headline by name to a concrete one-state,
one-household, one-operator economy (constant unit data, `θ = 1 / 2`,
`p = 1`). The worked example remains arithmetic, not the headline
witness. This does not link the supplied law field or joint kernel to
the Stage 1195 stationary law; that link remains OPEN and the status
remains PARTIAL with no label upgrade.
`assembly_drop_hlink_NEGATIVE` keeps the one-state cash model, drops
the named hypothesis `hlink` (`cashS = -1` against cash identically
`1`), and shows pathwise solvency then does not imply law solvency.
These additions were not compiled in this backfill round; CI is the
verdict.

## Batch F hollow audit

PARTIAL assembly of supplied parts. The Stage 1193 economy, joint kernel, law, cash, dispatch and sharing data are supplied and packed. Stage 1195 stationary aggregates are bound to the assembled economy. The supplied law field and joint kernel links are OPEN. Worked example is arithmetic; the assembly structure witness above is separate and does not close those links.
