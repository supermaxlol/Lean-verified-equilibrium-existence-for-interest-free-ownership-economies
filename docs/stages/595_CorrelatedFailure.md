# Stage 595 — CorrelatedFailure

Status: PROVED

File: [`formal/CorrelatedFailure.lean`](../../formal/CorrelatedFailure.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 1 linter warning, not errors).

Closes the stage 562 open item "several projects with correlated failures" for the log, representative-household case.

Setup: finite states S with probabilities p; projects J paying X j s ≥ 0; any correlation of failures. Assumptions: a
joint-failure state s0 (all projects pay zero) has positive probability; some state with positive aggregate payoff has
positive probability. Household: log utility, cash wealth W, cash pays one in every state (no interest).

Results (file `CorrelatedFailure.lean`):
- `root_exists`: a cash level m ∈ (0, W) solves ∑ p (1 − W/(m + D)) = 0 (IVT on [p(s0)W/2, W]).
- `sum_price`: prices q j = W ∑ p X j/(m + D) sum to W − m, so cash m > 0 remains after buying all shares.
- `optimal`: holding one share of every project maximises expected log wealth (log x ≤ x − 1 argument): all markets clear.
- `price_cov`: q j = E[X j] + W·(E[X j/c] − E[X j]E[1/c]), c = m + D. A project is discounted when it pays where the
  others pay, i.e. correlated failure lowers its price; a project paying in bad aggregate states can sell above its
  expected payoff.
- `aggregate_discount`: ∑ q j < E[D] (strict Jensen via the tangent bound 1/c ≥ (2k − c)/k², strict at s0).

Still OPEN: CRRA, heterogeneous households with correlated projects, embedding into stage 524.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 602: pricing part of different beliefs / different γ (CRRA embedding still OPEN).
- Whatever the list does not cover stays OPEN.
