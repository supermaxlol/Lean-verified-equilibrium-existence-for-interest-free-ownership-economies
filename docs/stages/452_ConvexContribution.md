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

Four tests: `underprovision_witness` applies `underprovision` and `best_unique` at `θ=2`, `κ=1`, `lam=0`, `n=2`: the best contribution is `1`, half the efficient `2`, and contributing `0` is strictly worse. `underprovision_NEGATIVE` keeps `θ, κ, n` and drops the named hypothesis `hl1` (`lam < 1`) at `lam=1`, where the best contribution equals the efficient level. Composition: OPEN for an earlier stage — this module imports only Mathlib; the payoff quadratic is maximised here from scratch. Hollow: the conclusion compares the computed contribution `1` with the efficient `2`, not a supplied field.
