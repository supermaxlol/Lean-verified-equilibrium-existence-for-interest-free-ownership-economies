# Stage 469: discounted infinite-horizon welfare under mixed payout rules

Status: PROVED

File: [`formal/DiscountedMixedWelfare.lean`](../../formal/DiscountedMixedWelfare.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 10 clean audits, no sorryAx).

## Setup
This uses the dynamic of stages 463–464. A fraction `lam` of output goes to contributors and `1 − lam` is paid pro rata to holdings. Contributions buy holdings, so the rule changes future shares. Date-`t` total surplus is discounted by `β^t`, with `0 ≤ β < 1`, and summed over an infinite horizon. `S(lam)` is the equal-holdings surplus level, `c(lam) = θ²(1−lam)²/(2κ)`, and `G₀` is the initial squared share gap.

## Results
- `W_formula`: `W_t = β^t S(lam) − c(lam) G₀ β^t P_t²`.
- `P_bounds`: `0 ≤ P_t ≤ 1`.
- `W_bounds`: `β^t (S − c G₀) ≤ W_t ≤ β^t S`.
- `W_summable`: the infinite discounted sum exists.
- `value_bounds`: `(S − c G₀)/(1 − β) ≤ Σ_t W_t ≤ S/(1 − β)`.
- `value_pro_rata`: with `lam = 1` the value is exactly `S(1)/(1 − β)`.
- `Seq_le_one`: `S(lam) ≤ S(1)` for every `lam`.
- `pro_rata_best`: for every `lam ∈ [0, 1]`, discounted total surplus is at most its value under `lam = 1`. Paying all output to contributors maximises discounted total surplus.

## Reading
This is total surplus (efficiency), not its distribution. Stages 460, 465 and 466 show that the surplus-maximising rule is not preferred by every household, so choosing a rule remains a normative and governance question.

## Open
- A closed form for `Σ β^t P_t²` when `0 < lam < 1`.
- Discounted sums under risk aversion or power costs (their dynamics: stages 467, 468).

Four tests: `pro_rata_best_witness` applies `pro_rata_best` and `value_pro_rata` at `θ=κ=1`, `lam=1/2`, `β=1/2`, holdings `(3,1)`: the discounted total is at most the pro-rata value `2`. `W_bounds_NEGATIVE` keeps `θ, κ, lam` and the holdings and drops the named hypothesis `hβ` (`0 ≤ β`) of `W_bounds` at `β=-1`, date 1, where the lower bound fails. Composition: date-`t` surplus is stage 464's `msurplus_iterate`. Hollow: the pro-rata value `2` and the negative bound are computed, not supplied.
