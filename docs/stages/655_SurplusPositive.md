# Stage 655: SurplusPositive

Status: PARTIAL

File: [`formal/SurplusPositive.lean`](../../formal/SurplusPositive.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx; 1 linter warning, not errors).

**Question (654 open item):** Does the 654 step have positive aggregate saving? Stage 510's admissible states (`Good`) need this.

**Answer:** Yes, under a marginal-value condition.
- `V_deriv` gives the derivative of the one-period-ahead value.
- `opt_pos`: if saving the first unit is worth more than consuming it, every optimal saving is strictly positive. Formally the condition is `1/y < γ Σ π_t a_t / c_t`. The proof: a best choice at zero would need a nonpositive right derivative there.
- `cycle_pos`: suppose some household saves a positive amount when the anticipated aggregate is 0. Then 654's fixed point has `A > 0`, because the intermediate-value root cannot be at 0.

**Reading the condition:** at `A = 0`, next period's lump sum `c` is only the household's surplus share. So the condition says the foreseen surplus is small relative to `γ · y ·` the expected return. It holds whenever the foreseen surplus is small enough, since the right-hand side grows without bound as `c → 0`.

**Not claimed:** uniqueness of the step.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 656: step uniqueness under monotone ratio.
- Whatever the list does not cover stays OPEN.
