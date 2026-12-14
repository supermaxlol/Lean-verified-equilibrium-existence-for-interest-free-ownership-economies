# Stage 669: consumption and saving with any elasticity of intertemporal substitution (517's EIS = 1 limit, household level)

Status: PROVED

File: [`formal/EISPlan.lean`](../../formal/EISPlan.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 2 linter warnings, not errors).

Stage 517 valued consumption now and wealth later by log c + γ·log CE, which fixes the elasticity at one. Here the felicity is U(c) = c^ρ/ρ with ρ = 1 − 1/ψ, for any elasticity ψ > 0, ψ ≠ 1. Wealth later is any certainty equivalent M that is homogeneous of degree one: CRRA (516/660), risk neutral (659), or mixed (661/668). m is the best certainty equivalent per unit spent at prices q, attained by a portfolio z* (from 660/668).

- **(i) `tangent`, `tangent_strict`.** U lies below its tangent lines, strictly away from the point of tangency. The proof uses Bernoulli for 0 < ρ < 1, and exp ≥ 1 + x with log x ≤ x − 1 for ρ < 0.
- **(ii) `plan_optimal`.** The first-order plan is the best affordable plan. By homogeneity, the portfolio problem separates: only m matters.
- **(iii) `consumption_unique`.** Every equally good plan has the same consumption.
- **(iv) `foc_solution`.** Consumption is c₀ = y / (1 + (γ·m^ρ)^ψ), with 0 < c₀ < y. At ψ = 1 this is 517's y/(1 + γ).
- **(v) `attained`.** The plan (c₀, (y − c₀)·z*) is affordable and reaches the bound.

**Still OPEN:** with ψ ≠ 1, the saving rate depends on prices through m. So the market step, a Fisher market with price-dependent budgets, is not proved here.
