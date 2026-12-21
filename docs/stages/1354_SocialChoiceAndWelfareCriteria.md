# Stage 1354: Social choice and welfare criteria

**Status: PARTIAL.** Milestone 8 (closure map row: partial —
1286 welfare sign flip, 1206 frontier no-scalarisation, draft
1299 criterion dependence; gap: criteria comparison stated
once, normatively explicit). This stage states the comparison
once over a common allocation space. Integrated in v2.32;
Stage 1299 is context only and is not imported.

**Normatively explicit.** The choice of criterion —
utilitarian sum, which weights, maximin floor, Pareto
restraint, which voting rule — is a value judgement supplied
to the model, never derived inside it. No theorem here derives
it. What is derived is the consequence of each supplied
choice: forced agreement on Pareto-comparable pairs,
disagreement off them, the exact weight where a weighted
ranking flips, and non-existence of scalar weights or scores
representing certain frontier and majority orderings.

## Model

Allocations `c : ι → ℝ` over a finite agent set `ι`. A
`Criterion` is a supplied score function with one discipline:
monotonicity in every agent's allocation. Four criteria
compared on the common space: utilitarian sum
(`utilitarianScore`/`utilitarianCriterion`), weighted sum with
supplied weights (`weightedScore`/`weightedCriterion`,
nonnegative weights as hypothesis), maximin floor
(`floorScore`/`floorCriterion`, worst-off agent's allocation),
and Pareto dominance (`ParetoWeak`/`ParetoDominates`), a
partial order rather than a score. Majority rule over a menu
(Stages 1265/1267) is the social-choice counterpart.

## Results

- `pareto_weak_agreement` / `pareto_strict_agreement`: if `c`
  is weakly better than `d` for every agent, every monotone
  criterion scores `c` at least as high; under Pareto
  dominance, every strictly Pareto-respecting criterion ranks
  `c` strictly above `d`. Criterion choice is irrelevant on
  Pareto-comparable pairs.
- `utilitarian_strict` / `weighted_strict`: the utilitarian
  sum and any weighted sum with strictly positive weights
  strictly respect Pareto dominance. Weight positivity — every
  agent counts — is supplied, stated as hypothesis.
- `weight_threshold_flip`: two-agent trade-off (`c` better for
  agent 0, worse for agent 1), weight `t` on agent 0, weight
  1 on agent 1: ranking flips at exact threshold
  `(d 1 - c 1) / (c 0 - d 0)` — below it `d` above `c`, at it
  a tie, above it `c` above `d`. Threshold derived; which side
  of it society sits on is the supplied judgement.
- `disagreement_implies_incomparable`: if one monotone
  criterion strictly ranks `c` above `d` and another strictly
  ranks `d` above `c`, neither allocation is weakly
  Pareto-better than the other. With the agreement theorems,
  disagreement between monotone criteria lives exactly off the
  Pareto order.
- `floorScore_bounds`: floor score is weakly below every
  agent's allocation and weakly above any common lower bound.
- `cited_welfare_sign_flip`: Stage 1286
  `welfare_sign_not_unambiguous` cited — utilitarian log
  welfare ranks interior split `![1/4, 3/4]` above vertex
  `![0, 1]` at every background `y > 0`; supplied
  patience-weighted criterion agrees at background `1/10`,
  reverses at background `1`. Beside it Stage 432
  `full_payout_pareto` (every full-payout rule Pareto
  efficient; Pareto does not rank distribution rules),
  `pro_rata_not_utilitarian`, `equal_violates_rights`
  (utilitarian ranks equal above pro rata; owner receives
  strictly less under equal).
- `cited_frontier_no_scalar_ranking`: Stage 1206
  `resilience_frontier` and `no_free_resilience` cited whole,
  quantified — frontier monotonicities, payment identity,
  past-full-cover pure cost, statewise payment for any
  consumption improvement, incidence cannot fall below the
  loss. No scalar ranking across the three frontier objectives
  is claimed there; weights among objectives would be the same
  supplied judgement as welfare weights.

## NEGATIVE

- `criteria_disagree_NEGATIVE` (headline): same pair
  `c = ![4, 1]`, `d = ![2, 2]` — utilitarian ranks `c` above
  `d` (5 > 4), floor ranks `d` above `c` (2 > 1), weights
  `![1, 3]` rank `d` above `c` (8 > 7), weights `![3, 1]`
  rank `c` above `d` (13 > 8), neither Pareto-dominates the
  other. No criterion-free ranking exists.
- `floor_weak_not_strict_NEGATIVE`: `![2, 1]` Pareto-dominates
  `![1, 1]`, both floor scores equal 1. The floor counts no
  improvement leaving the worst-off agent unchanged; floor and
  sum criteria differ on what an improvement is.
- `frontier_point_no_scalarisation_NEGATIVE`: `![1, 1]` is
  Pareto-incomparable with both `![3, 0]` and `![0, 3]`, yet
  every nonnegative weight vector scores it weakly below at
  least one extreme. Nonconvex frontier points can be
  undominated and invisible to every scalarisation.
- `majority_cycle_no_score_NEGATIVE`: Stage 1267
  `majority_cycle` cited (A beats B, B beats C, C beats A,
  nothing unbeaten) and derived consequence: no score function
  on constitutions represents majority-beats as strict score
  increase. Stage 1265 `rule_choice_not_chosen` first leg
  cited beside it: majority carries the challenger,
  supermajority neither side, capped weights the status quo,
  on one menu at one share profile.

## Witness

`witness_criteria`: all headline hypotheses discharged
numerically. Disagreeing pair with all values computed
(utilitarian 5/4, floor 1/2, weights `![1, 3]` 7/8, weights
`![3, 1]` 13/8); flip threshold `(2 - 1) / (4 - 2) = 1/2`
with weight `1/4` ranking `d` above `c`, weight `1/2` tying,
weight `1` ranking `c` above `d`, through
`weight_threshold_flip` at hypotheses `2 < 4`, `1 < 2`;
`![3, 3]` Pareto-dominates `![2, 2]` with all criteria
agreeing (utilitarian 6 > 4, floor 3 > 2, weights `![1, 3]`
12 > 8); frontier triple at equal weights, `![1, 1]` scoring
2 weakly below `![3, 0]` at 3.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Criterion choice (sum / weights / floor / Pareto / voting rule) | Supplied | value judgement, never derived |
| Weights and their positivity/nonnegativity | Supplied | hypotheses wherever used |
| Allocations compared | Supplied | exhibits |
| Patience profile, background, pool (1286 leg) | Supplied | Stage 1286 |
| Policy space, law, holding cost (1206 leg) | Supplied | Stage 1206 |
| Payoff matrix, shares, quota (1265/1267 legs) | Supplied | Stages 1265, 1267 |
| Agreement on Pareto-comparable pairs | Derived | monotonicity only |
| Strictness of sum criteria; non-strictness of floor | Derived | |
| Flip threshold `(d 1 - c 1) / (c 0 - d 0)` | Derived | |
| Headline disagreement; incomparability from disagreement | Derived | |
| Non-scalarisability of `![1, 1]` | Derived | nonnegative weights |
| No score represents majority cycle | Derived | from Stage 1267 cycle |

## Built on / not claimed

Built on Stage 1286 (`FloorDesignCosts`), Stage 1206
(`ComputeResilienceWelfareBoundary`), Stage 432
(`GovernanceWelfare`), Stage 1265 (`VotingRulesOnMenu`,
through Stage 1267 imports), Stage 1267 (`AmendmentCycles`).
All cited names and signatures grep-verified against
`formal/`; cited statements used as proved there, with named
arguments for section-implicit parameters (`S`, `ι`, `κ`,
`H`). No cited signature was unusable; the only legs proved
directly rather than cited are this stage's own criteria
theory (agreement, threshold, disagreement, scalarisation,
score non-representability), which has no landed counterpart.

Not claimed: that any criterion is correct; agreement off
Pareto-comparable pairs; scalarisability of frontier points in
general; rationalisability of majority rule; an Arrow-style
impossibility over all social welfare functions (only the
concrete cycle); leximin refinements; criteria over lotteries
or paths beyond the cited legs; endogenous formation of the
criterion; any number about a real economy.

## Gaps and CI risks

Gaps: PARTIAL as above — four criteria and one majority menu,
not a characterisation of all criteria; floor is plain
maximin, no leximin; weighted threshold is two-agent;
scalarisation NEGATIVE is the three-point nonconvex exhibit,
not a general nonconvex-frontier theorem.

CI risk: stage is integrated, integrated in v2.32, not compiled;
no local oleans, so the integration build and axiom harvest
are the integrated library build check. Main risks: the quantified
restatements in `cited_frontier_no_scalar_ranking` and
`cited_welfare_sign_flip` matching their sources exactly
(instance binders, implicit `κ`/`T`, transitive names
`ComputeLossIncidence.Incidence`/`Exhausts`,
`ComputeIncomeRiskSharing.Income`/`Transfer`/`Balanced`);
`Finset.le_inf'`/`inf'_le` argument order in the floor legs;
`simp [weightedScore, Fin.sum_univ_two]` reducing
`![t, 1] 0`/`![t, 1] 1` in `weight_threshold_flip`;
`norm_num` evaluating `![a, b] i` entries after `fin_cases`;
definitional unfolding of `Criterion.score` projections in
`utilitarian_strict`, `weighted_strict` and the `change` step
of `floor_weak_not_strict_NEGATIVE`.

## Priority 1 and 3 audit

`pareto_agreement_witness` now applies forced agreement at three against two for both agents. `witness_criteria` already applies the weight threshold flip. The existing NEGATIVE results use the same allocation space.

## Backfill audit (2026-12-21)

Pair already present, so no Lean change in this round and no
`Witness1354` module exists or was added.
`pareto_agreement_witness` applies `pareto_strict_agreement`,
`pareto_weak_agreement`, `utilitarian_strict` and
`weighted_strict` by name at `![3, 3]` against `![2, 2]`, and
`witness_criteria` applies `weight_threshold_flip` by name at
the disagreeing pair; the same-model NEGATIVEs are
`criteria_disagree_NEGATIVE`, `floor_weak_not_strict_NEGATIVE`
(monotonicity without strict Pareto respect),
`frontier_point_no_scalarisation_NEGATIVE` and
`majority_cycle_no_score_NEGATIVE`. Label checked: PARTIAL in
both the formal header and this note, retained and not
upgraded. Count by plain read: 26 declarations, each with a
qualified `#print axioms` line. Not compiled in this round;
this audit is a plain-read check only and the CI/lane verdict
remains the compiler verdict.
