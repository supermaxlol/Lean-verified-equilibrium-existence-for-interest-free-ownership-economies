# Stage 388: two dates, consumption today, incomplete markets tomorrow

Status: PROVED

Lean 4.35 + Mathlib. 18 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. Source: [`formal/TwoDateIncomplete.lean`](../../formal/TwoDateIncomplete.lean).

## What is proved

`exists_equilibrium_two_date`: in the two-date incomplete-markets (Radner) economy with one good,
date-0 consumption, `J` assets with arbitrary (incomplete, possibly redundant) date-1 payoffs and
heterogeneous CRRA utility `u(c) + β·E u(payoff)`, there are positive date-1 state prices, date-0
consumption and portfolios such that the date-0 good and every asset market clear, consumption is
positive at both dates, and each plan is optimal among all affordable plans with positive consumption.

## How

A reduction to stage 386: date 0 becomes an extra state and the date-0 good an extra asset paying
1 only there (`pay_dA_none`, `pay_dA_some`, `EU_dA`, `cost_dA`). Stage 386's theorem is reproved in
the file (planner on the marketed span, Brouwer on the weights).

## Limits (stated honestly)

* Two dates and one good. Date-1 endowments are portfolios (marketed), as in stage 386.
* Classical result; what is new is the machine-checked proof. Three or more dates: stage 390.

Four tests (fix brief section 1). Witness:
`witness_exists_equilibrium_two_date` checks every hypothesis for two
households, states and assets with beliefs `1 / 2`, discount factors
`![1, 2]`, log utility (`γ = ![1, 1]`), payoffs `![![1, 2], ![2, 1]]`,
date-`0` endowments `![2, 1]` and endowment portfolios
`![![1, 0], ![0, 1]]`, and applies `exists_equilibrium_two_date`.
NEGATIVE: `exists_equilibrium_two_date_NEGATIVE` drops the named
hypothesis `he0 : ∀ i, 0 < e0 i` with date-`0` endowments `![0, 0]`;
every other hypothesis holds, but positive date-`0` consumption for
both households cannot clear against zero aggregate endowment, so no
equilibrium exists. Composition: OPEN across stages — apart from the
Brouwer fixed-point import the file restates the stage 386 economy
rather than importing it; inside the file the headline is proved from
the augmented one-period theorem. Hollow: state prices, consumption,
portfolios, clearing, affordability and optimality are derived by the
headline.
