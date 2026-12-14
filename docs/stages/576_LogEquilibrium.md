# Stage 576: LogEquilibrium

Status: PROVED

File: [`formal/LogEquilibrium.lean`](../../formal/LogEquilibrium.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 1 clean audit, no sorryAx; 2 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Equilibrium with log utility (`γ = 1`), the last step of the Gap C redesign.

Stage 575 (`UtilTree`) gives an equilibrium for any `Util`. Take every household's utility to be
stage 574's `logCap E`: `log c` up to `E`, and `log E + 1 − E / c` above. Choose `E` above the
total endowment. The proof then has two steps.

1. Each household's equilibrium consumption is below aggregate consumption. That equals aggregate
   endowment, which is below `E`. So `ũ = log` along every equilibrium plan.
2. The plan is also log-optimal. Above `E`, `ũ` lies below `log`, so a pointwise comparison does
   not work. Suppose instead some masked plan with positive consumption had strictly higher
   expected log utility. Then a small step toward it keeps consumption below `E`, where
   `ũ = log`. Concavity of `log` makes that step strictly better, which contradicts
   `ũ`-optimality.

Result `log_equilibrium_exists`: the conclusion of stage 390's `equilibrium_exists`, for
`u = log` (`γ = 1`).

With stages
574–575 this closes Gap C at `γ = 1`.
