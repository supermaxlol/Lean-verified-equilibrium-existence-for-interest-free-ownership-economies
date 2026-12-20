# Stage 784 — CommonSpan: what households share under incomplete markets with different beliefs and different γ

Status: PROVED

File: [`formal/CommonSpan.lean`](../../formal/CommonSpan.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## Context
- 602 (public, Lean-clean): each household prices the projects it holds with its own kernel.
- 767 (Lean-clean, NEGATIVE): with incomplete markets there is in general no common kernel and no common
  overweighting.

This stage proves the part that is common. Each household has its own belief `π_h`, risk aversion `1+δ_h`, savings
and holdings, and is at its optimum at common prices `q` (602's `Kkt`). Its state prices are `φ_h = π_h · M_h`.

## Results
- `span_price`, `span_common`: every household values any combination of the projects it holds at that
  combination's cost. So households holding the same projects value every payoff in their span identically.
- `diff_orth`: two households' state prices differ by a vector orthogonal to every project both of them hold.
- `common_kernel`: if both hold every project and payoffs span the states, their state prices are equal. A common
  kernel therefore exists in the spanning case, and 767 shows it can fail otherwise.
- `long_bound`: every household values any long portfolio at most at its cost.
- `joint_failure_common`: in a joint-failure state (every project pays least), every household's risk-adjusted
  weight is at least its own belief. So every holder prices joint failure at a premium.

## Item 8 status
CLOSED as a characterization:
- existence: 516/524;
- each holder's pricing: 602;
- what all households share: 784;
- what fails without spanning: 767.

Not claimed: a closed form for prices when γ differs across households. No aggregation result is expected. Prices
are characterized by the first-order conditions.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair was present in
`formal/CommonSpan.lean`; added `CommonSpan.long_bound_witness`
(two states, beliefs `![1/2, 1/2]`, storage plus a risky project
paying `![0, 2]`, holdings `u = ![1, 0]`, prices `q = ![1, 2]`:
the long portfolio `a = ![0, 1]` is valued at most at its cost
`2`, by `long_bound` applied by name, the household's `Kkt`
verified concretely) and
`CommonSpan.long_bound_without_nonneg_portfolio_NEGATIVE` (same
household and `Kkt` with the short portfolio `a = ![0, -1]`,
dropping the named hypothesis `ha : ∀ j, 0 ≤ a j`; kernel value
`-1` exceeds cost `-2`, so the conclusion fails), each with a
qualified `#print axioms`. **Label mismatch flagged:** this note
said PROVED while the module header carried no status label; the
header has been aligned to `Status: PROVED.` so header and note
agree. Honest status of this round: the additions are **not
compiled** (no local compile run) and the new axiom audits are
**not in evidence** until a compile/CI verdict covers them; the
compiled/audit evidence above is for the pre-existing
declarations.
