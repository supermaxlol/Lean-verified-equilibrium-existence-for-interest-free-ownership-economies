# Stage 579: LowRiskEquilibrium

Status: PROVED

File: [`formal/LowRiskEquilibrium.lean`](../../formal/LowRiskEquilibrium.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 11 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Equilibrium for CRRA households with any risk aversion `γ_i > 0`
(Gap C at `γ < 1`; with stages 576–577 every `γ_i > 0` is covered, mixed freely).

For `γ < 1` put `p = 1 − γ ∈ (0,1)`, so `u c = c^p / p`. This `u` is bounded below, so stage 574's
level floor gives nothing. The fix is a floor from the first-order condition.

(1) `lowU p δ E`: `u` on `[δ, E]`, a log tail below `δ` (`→ −∞`, so stage 574's level floor
    applies), and the stage-574 cap above `E`. It is `C¹`, strictly concave, bounded above, and
    `ũ'(z)·z ≤ E^p` for every `z > 0`.
(2) `foc`: at an optimum, stepping a fraction `t` toward the endowment plan cannot help. Concavity
    (the tangent at the new point) gives `∑ π ũ'(z)(c − e) ≥ 0` with `z = (1−t)c + t e`.
(3) `floor_bound`: hence `(1−t) π_n ũ'(z_n) e_n ≤ E^p ∑ π`.
(4) `low_opt`: take `t = δ/E`. If `c_n ≤ 2δ` then `z_n ≤ 3δ`, so `ũ'(z_n) ≥ (3δ)^{p−1}`, which is
    huge for small `δ` (`pick`): contradiction. So every equilibrium plan lies in `(2δ, E)`,
    where `ũ = u`, and the lift (stage 577's argument on `[δ, E]`, `lift2`) gives optimality for
    `u` itself.
(5) `crra_equilibrium_exists`: households with arbitrary `γ_i > 0`.

## Witness and NEGATIVE

Witness: `crra_equilibrium_exists_witness`.
It uses the stage 575 witness economy.
Risk aversion is `1 / 2` for household `0` and `2` for household `1`.
Every headline hypothesis is checked. The headline is then applied.

NEGATIVE: `crra_equilibrium_exists_NEGATIVE`.
The same economy has endowment `0` everywhere.
This drops the endowment positivity hypothesis `he`.
Positive consumption cannot sum to zero endowment.
So the headline conclusion fails.

Limits: the witness applies the headline to that one economy; no explicit
prices `q` or portfolios `θ` are exhibited. The NEGATIVE drops only the
endowment positivity hypothesis `he` (endowment `0` everywhere).
