# Stage 662: uniqueness in the markets of stages 659 and 661

Status: PARTIAL

File: [`formal/FisherUnique.lean`](../../formal/FisherUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 7 linter warnings, not errors).

`Eqm B M x q` is ANY competitive equilibrium: prices are positive, markets clear, budgets bind, every holding is optimal among affordable holdings, and every value is positive. It is not only the equilibrium constructed in stages 659 and 661.

- **(i) `ratio_le`.** By homogeneity alone, M_k(z)/M_k(x_k) ≤ q·z / B_k for every z ≥ 0. The proof scales z up to the budget, or uses M(0) = 0.
- **(ii) `eqm_maximises`.** Every equilibrium allocation maximises the Eisenberg–Gale objective. The proof combines log a − log b ≤ a/b − 1 with (i) and with clearing, which gives Σ B = Σ q.
- **(iii) `values_unique`.** If every M_k is concave, all equilibria give every household the same certainty equivalent. The proof takes the midpoint of two equilibria and uses strict concavity of log.
- **(iv) `linear_ge`, `linear_price`, `prices_unique`.** In the risk-neutral (linear) case, q_j = max_k B_k v_kj / u_k, which follows from the spending identity. Since the values u_k are unique by (iii), equilibrium prices are unique.

**Not claimed:**
- price uniqueness for general concave M_k, including mixed CRRA markets (on paper via the dual programme, not formalised);
- uniqueness of the allocation, which can fail: households with identical linear values can swap holdings.

No derivatives are used anywhere in this stage.
