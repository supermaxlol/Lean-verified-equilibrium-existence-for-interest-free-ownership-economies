# Stage 595: CorrelatedFailure

Status: PARTIAL. CRRA, heterogeneous households and embedding into stage 524 remain OPEN.

File: [`formal/CorrelatedFailure.lean`](../../formal/CorrelatedFailure.lean). Status: previously **compiled** (full compile against the repository imports: 0 errors, no sorryAx; 1 linter warning, not errors); with the witness and NEGATIVE below there are now 7 `#print axioms` audits, pending a compile verdict for the two new declarations in this round.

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

## Witness and NEGATIVE

Witness: `optimal_witness`.
Two states with probabilities `![1 / 2, 1 / 2]`, two projects
`![![0, 1], ![0, 2]]` failing together in state `0`, wealth
`W = 8 / 5`, clearing cash `m = 1`, prices `![1 / 5, 2 / 5]`.
Every headline hypothesis (`hp`, `hp1`, `hW`, `hc`, `hr`, `ha` for
the holding `![2, 0]`, final wealth `![6 / 5, 16 / 5]`) is checked,
and `optimal` is applied by name: holding `![2, 0]` is no better
than holding one share of every project.

NEGATIVE: `optimal_ha_drop_NEGATIVE`.
The same model and prices with the holding `![10, 10]`, dropping the
named hypothesis `ha : ∀ s, 0 < wealth W (price p W X m) X a s`;
`hp`, `hp1`, `hW`, `hc` and `hr` are retained.
Final wealth is `![-22 / 5, 128 / 5]`, so `ha` indeed fails, and
since `Real.log` of a negative number is the log of its absolute
value, the formal utility of `![10, 10]` exceeds that of one share
of every project: the optimality conclusion fails without `ha`.

Limits: the witness checks one alternative holding at one clearing
price vector; it does not re-witness `root_exists`, `price_cov` or
`aggregate_discount`. The NEGATIVE exploits the formal `Real.log`
extension to negative wealth, not an economically admissible
holding. The file header labels the stage PARTIAL: the theorems are
proved under the stated assumptions, and the OPEN extensions above
(CRRA, heterogeneous households, embedding into stage 524) remain
OPEN except as the update records.
