# Stage 649: WindDownEmbed

Status: PARTIAL

File: [`formal/WindDownEmbed.lean`](../../formal/WindDownEmbed.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 3 linter warnings, not errors).

**Question (538/543/552 OPEN):** Can the wind-down branch be embedded in the equilibrium economy, so that failure is priced?

**Answer:**

A failed project has per-unit salvage `a` and per-unit outside claims `c`. Its owners' per-unit payoff is set to `R = max(0, a − Σc)`. A successful project keeps its payoff `ρ`.

- `rest_scale`, `wind_delivers`: at capacity `X`, the wind-down of stage 538 pays claimants first. Owners are then paid by holding share, and each holder `h` receives exactly `R · u_hj`.
- `wind_claims`: claimants receive `min(Xa, X Σc)`.
- `wind_accounts`: the total is kept and every balance stays nonnegative.
- `branch_delivers`: each project ends in either settle or wind. In both branches, holder `h` receives exactly `R s j · u_hj`.
- `income_from_branches`: summed over projects, these receipts equal the stage-491 payoff `W` in household income.
- `withFailure`, `failure_step_exists`, `failure_path`: the stage-491 economy with failure payoffs meets all its hypotheses. So equilibria exist and the savings path is unique, with failure priced in.

**Scope:**
- The embedding is made in stage 491's `Economy`, which stage 524 builds on through `eco P`.
- Stage 524's tilt and pool layers act on these payoffs. I have not re-checked them in this draft.
- Remaining exclusion: joint failure of every project in some state (`hcov`). Stages 595–600 cover that case using cash.

**Overlap:** Stage 552 (FailureBranch) is accounting only, with shares read off the outcome. Stage 556 prices failure for one project only. Stage 649 adds the equilibrium-pricing link, for many projects with salvage net of claims. It does not duplicate either stage.
