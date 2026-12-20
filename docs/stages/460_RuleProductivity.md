# Stage 460: productivity that depends on the distribution rule

Status: PROVED

File: [`formal/RuleProductivity.lean`](../../formal/RuleProductivity.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 5 clean audits).

## Setup
- The rule gives pro-rata weight `lam`. With stage 452, each of `n` households keeps the fraction `α = lam + (1−lam)/n` of the return to its own contribution.
- Each household contributes `c* = θα/κ`.
- Surplus per household is output `θc` minus cost `κc²/2`.

## Results
- `surplus_at_best`: surplus is `θ²α(2−α)/(2κ)`.
- `surplus_strictMono`: surplus strictly increases in `α` for `α ≤ 1`, and so (452) in the pro-rata weight `lam`.
- `pro_rata_efficient`: `lam = 1` gives `α = 1` and the efficient surplus `θ²/(2κ)`.
- `loss_formula`: any `α` loses `θ²(1−α)²/(2κ)` per household relative to pro rata.
- `equal_split_example`: with `θ = κ = 1` and `n = 2`, equal split produces 3/8 per household against 1/2 under pro rata.

Together with 432, 434 and 450 (equal split can raise log welfare of a fixed payout), this is the central trade-off. Pro rata maximises what is produced; equalising maximises the welfare of a fixed amount. Neither dominates, and the choice is normative. It depends on how strongly contributions actually respond to incentives, which is an empirical question.

## Open
- Risk-averse responses here (stage 454 shows the ranking can flip).
- Infinite-horizon welfare combining both effects.

Four tests: `surplus_strictMono_witness` applies `surplus_strictMono`, `pro_rata_efficient` and `equal_split_example` at `θ=κ=1`: surplus rises from `3/8` at `α=1/2` to the efficient `1/2` at `α=1`. `surplus_strictMono_NEGATIVE` keeps `θ, κ` and drops the named hypothesis `hb` (`b ≤ 1`) at `b=2`, where surplus falls to `0`. Composition: the contribution behind the surplus is stage 452's best response `θα/κ`. Hollow: `3/8`, `1/2` and `0` are computed surplus values.
