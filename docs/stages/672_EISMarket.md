# Stage 672: the market step when saving depends on prices (669's open item)

Status: PARTIAL

Scope check: Says the market step exists for every EIS, though existence, uniqueness and box condition are hypotheses. The claims below are limited to what the Lean states.


File: [`formal/EISMarket.lean`](../../formal/EISMarket.lean). Axiom audits: 5 qualified `#print axioms` (`EISMarket.feq_closed`, `EISMarket.bang_per_buck`, `EISMarket.market_step`, `EISMarket.market_step_witness`, `EISMarket.market_step_hbox_drop_NEGATIVE`); `evidence/axioms/EISMarket.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first three, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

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


Limits (actual): `market_step` assumes, it does not prove, equilibrium existence (`hexist`) and equilibrium-value uniqueness (`hval`) at every budget vector in the box, continuity (`hσ`) of each saving function on the stated `m`-interval, and the box condition (`hbox`) that saving on that interval stays in `[lo k, y k]`; it also assumes `M k` continuous, homogeneous and monotone with `M k 1 > 0`, and `0 < lo k ≤ y k`. The box condition for stage 669's saving function is on paper in this stage (proved in 673), the derivation of `σ` from household optimisation is stage 669's, and uniqueness of the self-confirming step is not claimed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `market_step`. `market_step_witness`: one household and one issue (`Fin 1`), `M k z = z 0`, `lo = 1 / 2`, `y = 1`, constant saving `σ = 1 / 2`; equilibrium existence (`x = 1`, `q = B`) and value uniqueness in the box are checked in the model lemmas, and the headline is applied by name. `market_step_hbox_drop_NEGATIVE`: same household, issue, `M`, `lo` and `y`, with `hM`, `hhom`, `hmono`, `hμ`, `hlo`, `hly`, `hexist`, `hval` and `hσ` retained, named hypothesis `hbox` dropped via constant saving `σ = 2`; a self-confirming budget would equal `2`, outside the box `[1 / 2, 1]`. The singleton model checks non-vacuity and the necessity of `hbox`; with constant saving it does not exercise price-dependent saving or competition between households.
