# Stage 622 — EnvStationary

Status: PARTIAL

File: [`formal/EnvStationary.lean`](../../formal/EnvStationary.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 21 linter warnings, not errors).

Share dynamics in a stationary, dependent environment (Loynes–Brandt construction).

Windows form a two-sided sequence ω : ℤ → B whose law μ is stationary (time shift θ preserves μ). Windows may depend
on each other in any way.

- `Xf_eq`, `law_eq`: the forward chain over n windows equals the backward composition over the past of the shifted
  path, so the two have the same law.
- `converge`: forward chain converges in law to law(Zp), Zp = backward limit from the infinite past.
- `Zp_shift`: Zp(θω) = T(ω 0)(Zp ω) a.s. (stationary solution).
- `unique`: any solution with values in K equals Zp a.s. (uses merging uniform over starts, `UMerge`).
- `shares`: all three for share chains under stage 621's bounds, if a.e. path has infinitely many good windows in
  its past.
- `ergodic_full`: that holds when the backward shift is ergodic and P(good window) > 0 (Poincaré recurrence +
  ergodicity).

Scope: in a dependent environment the chain alone is not Markov, so "stationary law" means the stationary solution
Zp driven by the environment. Non-ergodic environments with no good windows on some component are excluded, as they
must be.
