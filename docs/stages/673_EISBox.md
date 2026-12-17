# Stage 673: the box condition for 669's saving functions (removes 672's last hypothesis)

Status: **PARTIAL**. The box exists. The market step assumes equilibrium existence and value uniqueness for every positive budget vector. Those inputs are supplied. Kappa is defined from supplied parameters. Its level is not pinned. Kappa level is OPEN.

File: [`formal/EISBox.lean`](../../formal/EISBox.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 2 clean audits, no sorryAx).

A household in stage 669 saves sav(m) = y·κ/(1+κ), where κ = (γ·m^ρ)^(1/(1−ρ)) and m is its certainty equivalent per unit spent.

- **(i) `sav_cont`, `sav_pos`, `sav_lt`.** sav is continuous for m > 0 and takes values in (0, y).
- **(ii) `box_exists`.** For any μ, Y > 0 there is lo ∈ (0, y] with lo ≤ sav(m) ≤ y for every m ∈ [μ/Y, μ/lo].
  - ψ > 1 (ρ > 0): saving rises with m, so lo = sav(μ/Y) works.
  - ψ < 1 (ρ < 0): saving falls with m. At m = μ/lo, κ = c·lo^β with β = −ρ/(1−ρ) ∈ (0, 1), so lo = min(y/2, (y·c/2)^(1/(1−β))) works.
- **(iii) `eis_market`.** This is stage 672's `market_step` with these saving functions and these lo. It needs no assumption on the saving functions. Existence (661/668) and uniqueness of values (662) at each positive budget vector remain as inputs, taken from those stages.

**Consequence:** with 669 and 672, the market step exists for every elasticity of intertemporal substitution. Each household holds its optimal plan, and its budget equals its own optimal saving at the equilibrium prices.

**Not claimed:** uniqueness of the step.
