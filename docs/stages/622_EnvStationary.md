# Stage 622 — EnvStationary

Status: PARTIAL

File: [`formal/EnvStationary.lean`](../../formal/EnvStationary.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx; 21 linter warnings, not errors).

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

## Witness and NEGATIVE

Witness: `shares_witness` (added in this round; none was present). Two
households, one window type, the two-sided environment constantly that
window with probability one, returns and contributions `![1, 1]`, `L = 1`,
`ε = 1`, `Gd = univ`, start `![1/2, 1/2]`; `shares` is applied by name
and its stationary-solution component `Zp (θ ω) = Tw (ω 0) (Zp ω)` holds
almost surely.

NEGATIVE: `shares_hgood_drop_NEGATIVE` (added in this round). The same
model with contributions `![0, 0]`, dropping the named hypothesis
`hgood` (`1 ≤ 0` fails); `gb`, `hε`, `hne`, `hGd`, `hθ`, `hfull`, `hΦ`
and `hx₀` are retained. The uniqueness component of the conclusion
fails: `![0, 1]` is a stationary solution with values in `Sx`, but the
backward limit from `![1/2, 1/2]` is `![1/2, 1/2]` itself.

Limits: the witness environment is constant, so it does not probe
genuine dependence across windows, the convergence-in-law or uniqueness
components, or `ergodic_full`; the NEGATIVE drops `hgood` by removing
contributions entirely, not by making good windows infrequent. The label
above already matches the file header (PARTIAL). The audit count above
is the actual 6 `#print axioms` declarations (4 before this round, plus
the two added here).
