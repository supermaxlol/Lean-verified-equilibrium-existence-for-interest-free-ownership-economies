# Stage 676: long-horizon saving for any elasticity and any homogeneous risk attitude (670's "other utilities")

Status: PARTIAL

File: [`formal/EZHorizon.lean`](../../formal/EZHorizon.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx).

Stages 670 and 671 solved the n-period plan for log utility only. Here the household has recursive (Epstein–Zin) preferences:
- power felicity U(c) = c^ρ/ρ, for any elasticity ψ ≠ 1;
- discount factor β;
- risk handled by any certainty equivalent M of next-period wealth that is homogeneous of degree one (CRRA of any risk aversion, risk neutral, or mixed).

With n periods left the value is A_n·U(W). Homogeneity makes each Bellman step exactly stage 669's one-period problem with γ = β·A_n.

- **(i) `value_eq`.** At 669's explicit plan, U(c₀) + γ·U(m(y − c₀)) = (1 + κ)^(1−ρ)·U(y), with κ = (γ·m^ρ)^ψ.
- **(ii) `bellman_step`.** Every affordable plan gives at most A_{n+1}·U(W), where A_{n+1} = (1 + (β·A_n·m^ρ)^ψ)^(1−ρ).
- **(iii) `bellman_attained`.** Consuming W/(1 + κ_n) and holding the rest in z* reaches that bound.
- **(iv) `horizon_value`.** The previous three hold for every horizon, with A_0 = 1 and every A_n > 0. By 669 `consumption_unique`, the optimal consumption is unique.

**Consequence:** the household keeps the same portfolio z* at every horizon. Its consumption rate does not depend on wealth and depends on prices only through m. This extends 670 beyond log utility.

**Not claimed:**
- A separate history-by-history plan theorem. The dynamic-programming step is applied period by period, as in 670.
- The infinite-horizon limit of A_n (on paper it exists when β·m^ρ is small enough).
- Time-varying prices in the non-log case (671 covers log only).
