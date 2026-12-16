# Stage 452: contribution responses with a convex cost

Status: PROVED

File: [`formal/ConvexContribution.lean`](../../formal/ConvexContribution.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 6 clean audits).

## Setup
- A household contributing `c` pays a cost `κ c²/2`.
- Each unit contributed returns `θ` to the enterprise.
- Under the mixed rule with pro-rata weight `lam` among `n` households, the contributor receives the fraction `α = lam + (1 − lam)/n` of that return.
- Its payoff is `θ α c − κ c²/2`.

## Results
- `best_response`, `best_unique`: the unique best contribution is `c* = θα/κ`. Any other contribution loses exactly `κ(c − c*)²/2`.
- `efficient`: the contribution that maximises total surplus is `θ/κ`.
- `underprovision`: `c* = α · θ/κ`, which is strictly below the efficient level whenever `lam < 1` and `n > 1`.
- `response_strictMono`: `c*` strictly increases in `lam`.
- `equal_split_positive`: under equal split (`lam = 0`), `c* = θ/(nκ) > 0`.
  - The response is continuous, so unlike stage 442 there is no all-or-nothing free-riding cliff.
  - The contribution falls like `1/n`.

## Open
- Risk-averse contributors.
- Contributions that pay off only at later dates.
