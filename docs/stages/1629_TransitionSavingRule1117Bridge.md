# Stage 1629 — TransitionSavingRule1117Bridge

# Transition saving rule bridge (Stage 1629)

Roadmap Joint Endogenous Equilibrium 1617--1666, Milestone 42,
Stage 1629: `TransitionSavingRule1117Bridge`. stage integrated in v2.33; not
integrated into the formal library and integrated in v2.33. Classified
BRIDGE by the overlap audit: the nonconstant transition saving rule
already exists (Stage 1117), its log-policy engine already exists
(Stage 1116), feeding that rule into household budgets and aggregate
capital clearing already exists under full depreciation with fixed
labour (Stages 1129--1130), and the partial-depreciation,
compute-augmented reading already exists (Stage 1177). This file
redefines no saving rule, policy path or household object. It only
reads those existing results at shared parameters `A`, `α`, `β`,
`δ`, `K0` in one headline: the Stage 1117 owner rule and its moving
share, the Stage 1177 partial-depreciation policy and its moving
share, and the Stage 1130 many-household equilibrium in which every
household is optimal and capital, goods and incomes clear. The
genuinely new joins -- aggregate saving derived from heterogeneous
rules along the transition, and returns derived from clearing
prices at the joint tuple -- are Stages 1631 and 1641/1643/1646,
not this bridge.

**Results.** `transition_saving_rule_budget_and_aggregate`
composes, inside its proof, `OwnerSavingPath.owner_plan_optimal_at_generated_returns` and
`OwnerSavingPath.saving_share` (Stage 1117),
`PartialDepreciationHouseholdSaving.policy_optimal_partial` and
`PartialDepreciationHouseholdSaving.saving_share_partial`
(Stage 1177), and `JointHouseholdSaving.equilibrium`
(Stage 1130). Stage 1116 `OwnerTransition.policy_optimal` is the
optimality engine inside both Stage 1117 and Stage 1177, and
Stage 1129 `WorkerCapital.worker_optimal` is the household
optimality engine inside Stage 1130; neither is re-applied or
restated here. No identification is supplied or claimed between
the Stage 1117 owner path `Ko`, the Stage 1177 policy wealth path
and the Stage 1130 capital path `Kp`: they are three readings of
the same log saving rule at shared parameters, and proving they
coincide at one joint tuple with derived returns is later work.

**Built on.** Stage 1117 (`OwnerSavingPath.Ko`, `Rk`, `Yk`,
`owner_plan_optimal_at_generated_returns`, `saving_share`, `constant_share_negative`),
Stage 1177 (`PartialDepreciationHouseholdSaving.grossReturn`,
`policyWealth`, `policyCons`, `saveShare`,
`policy_optimal_partial`, `saving_share_partial`,
`policy_not_constant`), Stage 1130 (`JointHouseholdSaving.Households`,
`Kp`, `Yp`, `kap`, `con`, `inc`, `equilibrium`), and through them
Stage 1116 (`OwnerTransition.Plan`, `policy_optimal`) and
Stage 1129 (`WorkerCapital.worker_optimal`).

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Technology and patience `A`, `α`, `γ`, `β`, depreciation `δ`, initial capital `K0`, initial policy wealth `a0` | Supplied, in the base ranges; `α + γ < 1` for the Stage 1177 reading |
| Stage 1117 hypothesis package `H` (masses, supplied incomes `m`, tastes, wage-only type) | Supplied; feeding Stage 1628 dividend income into `m` at the joint tuple is Stage 1636, not done here |
| Labour and compute paths `Lpath`, `Cpath` for Stage 1177, and positivity of its policy wealth path | Supplied paths, not chosen hours; chosen-hours consistency is Stages 1628/1632/1636 |
| Many-household data `hh` (labour endowments summing to one, initial capital summing to `K0`) | Supplied; hours are endowments here, as in Stage 1130 |
| Feasible plans `P`, `Pp` and convergence of both discounted utilities in each reading | Supplied hypotheses of Stages 1117 and 1177 |
| Owner optimality along the generated return path `Rk`, and the moving share `α * β - (1 - β) * (1 - δ) * K / Y` | Derived (Stage 1117 `owner_plan_optimal_at_generated_returns`, `saving_share`) |
| Partial-depreciation policy optimality at the dated gross returns, and net investment as the same moving share of compute-augmented output plus surviving capital | Derived (Stage 1177 `policy_optimal_partial`, `saving_share_partial`) |
| Marginal-product rent, capital clearing, goods clearing, income exhaustion, every household optimal among no-borrowing plans | Derived (Stage 1130 `equilibrium`) |
| Coincidence of `Ko`, policy wealth and `Kp` at one tuple; aggregate share from heterogeneous patience; returns from clearing prices; derived `κ` | Not claimed; Stages 1630, 1631, 1635, 1641, 1643, 1646 |

**NEGATIVE.** `constant_share_fails_at_second_state_NEGATIVE`: one
constant saving share cannot satisfy the Stage 1177 saving rule at
two states with different capital-output ratios, by
`PartialDepreciationHouseholdSaving.policy_not_constant` (Stage 1117
`constant_share_negative` read against compute-augmented output).
Off the stationary state the transition share genuinely moves; the
constant share of the earlier transition is not the households'
choice when `δ < 1`.

**Non-vacuity.** `witness_concrete` inhabits the Stage 1117
hypothesis package on `Fin 1` (unit mass, zero supplied income, unit
taste, `A = 1`, `α = 1 / 2`) and a Stage 1130 household population
on `Fin 1` with unit labour and unit initial capital, at which
capital and goods clear. The feasible plans, utility convergence
and Stage 1177 labour/compute paths remain supplied hypotheses and
are not witnessed here.

**Status: PARTIAL (BRIDGE).** The shared-parameter reading of the
Stage 1117 rule, its Stage 1177 partial-depreciation form and the
Stage 1130 many-household aggregate is proved as stated from the
named base theorems. This is not a derivation of aggregate saving
from heterogeneous household rules, not chosen hours, and not the
joint fixed point: incomes, labour paths, returns and the
coincidence of the three capital paths remain supplied or
later-stage objects exactly as tabled above.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
