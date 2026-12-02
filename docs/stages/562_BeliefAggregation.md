# Stage 562: BeliefAggregation

File: [`formal/BeliefAggregation.lean`](../../formal/BeliefAggregation.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Failure pricing with households who disagree.

Stage 556 has one representative household. Here there are any number of log households `i` with wealth `W i > 0`
and their own success probabilities `π i ∈ (0, 1)` for the same project.

(i) `demand_sum`: total demand equals the demand of one household holding all the wealth and believing the
    wealth-weighted average success probability `π̄ = ∑ W i π i / ∑ W i`.
(ii) `avg_mem`: `π̄ ∈ (0, 1)`.
(iii) `clearing_hetero`: so a clearing price exists, in `(0, π̄ X)`: the market prices failure at the wealth-weighted
      average belief, below the expected payoff under that belief.

Status: PROVED for log utility and one project. Individual holdings may be negative (short positions) when a
household's belief is below the price; whether shorting is allowed is a design choice not modelled here. Several
projects with correlated failures remain OPEN.
