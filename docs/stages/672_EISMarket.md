# Stage 672: the market step when saving depends on prices (669's open item)

Status: PARTIAL

Scope check: Says the market step exists for every EIS, though existence, uniqueness and box condition are hypotheses. The claims below are limited to what the Lean states.


File: [`formal/EISMarket.lean`](../../formal/EISMarket.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 5 linter warnings, not errors).

When the elasticity of intertemporal substitution is not one (stage 669), each household's saving depends on its equilibrium certainty equivalent per unit spent, m_k = M_k(x_k)/B_k, and so on prices. The question is whether a market step exists in which the budgets households bring to the issue market equal what they choose to save at that market's prices.

- **(i) `feq_closed`.** The Fisher-market equilibrium conditions define a closed set. Optimality is stated against strictly cheaper portfolios, which keeps the set closed.
- **(ii) `x_le_one`, `sumq_le`, `value_upper`, `value_lower`.**
  - Every equilibrium has holdings in [0, 1] and prices summing to at most total budgets.
  - Each household's value satisfies B_k·μ_k/Y ≤ M_k(x_k) ≤ μ_k, where μ_k is its value of one unit of every issue and Y is total income.
- **(iii) `bang_per_buck`.** At an equilibrium, every portfolio z satisfies M_k(z) ≤ m_k·(q·z). This is exactly the bound stage 669's `plan_optimal` needs.
- **(iv) `market_step`.** Some budget vector is self-confirming: B_k = σ_k(m_k) at an equilibrium (x, q). It assumes:
  - equilibria exist at every budget vector in the box (661/668);
  - equilibrium values are unique (662);
  - each saving function σ_k is continuous and maps the range of m_k into the box [lo_k, y_k].

  Proof: the unique values move continuously with budgets (651 `cont_of_unique`, projecting along the compact range of holdings and prices), and then Kakutani's theorem with a single-valued map gives the fixed point.

**Consequence:** with 669, each household's consumption y_k − B_k and holdings x_k form its optimal plan at prices q. So the market step exists for every elasticity of intertemporal substitution, which closes 517's EIS = 1 limit at the market level.

**Box condition (on paper):**
- For ψ > 1, the saving is increasing in m, so lo_k = min(σ_k(μ_k/Y), y_k) works.
- For ψ < 1, σ_k(m) ≥ c·m^(ρψ) with ρψ ∈ (−1, 0), and a small enough lo_k works.

**Not claimed:** uniqueness of the step.
