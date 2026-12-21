# Stage 662: uniqueness in the markets of stages 659 and 661

Status: PARTIAL

File: [`formal/FisherUnique.lean`](../../formal/FisherUnique.lean). Axiom audits: 5 qualified `#print axioms` (`FisherUnique.eqm_maximises`, `FisherUnique.values_unique`, `FisherUnique.prices_unique`, `FisherUnique.eqm_maximises_witness`, `FisherUnique.eqm_maximises_hhom_drop_NEGATIVE`); `evidence/axioms/FisherUnique.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

`Eqm B M x q` is ANY competitive equilibrium: prices are positive, markets clear, budgets bind, every holding is optimal among affordable holdings, and every value is positive. It is not only the equilibrium constructed in stages 659 and 661.

- **(i) `ratio_le`.** By homogeneity alone, M_k(z)/M_k(x_k) ≤ q·z / B_k for every z ≥ 0. The proof scales z up to the budget, or uses M(0) = 0.
- **(ii) `eqm_maximises`.** Every equilibrium allocation maximises the Eisenberg–Gale objective. The proof combines log a − log b ≤ a/b − 1 with (i) and with clearing, which gives Σ B = Σ q.
- **(iii) `values_unique`.** If every M_k is concave, all equilibria give every household the same certainty equivalent. The proof takes the midpoint of two equilibria and uses strict concavity of log.
- **(iv) `linear_ge`, `linear_price`, `prices_unique`.** In the risk-neutral (linear) case, q_j = max_k B_k v_kj / u_k, which follows from the spending identity. Since the values u_k are unique by (iii), equilibrium prices are unique.

**Not claimed:**
- price uniqueness for general concave M_k, including mixed CRRA markets (on paper via the dual programme, not formalised);
- uniqueness of the allocation, which can fail: households with identical linear values can swap holdings.

No derivatives are used anywhere in this stage.

Limits (actual): `eqm_maximises` assumes homogeneity `hhom` of every `M k`, positive budgets `hB`, and a full equilibrium `Eqm` (feasibility, positive prices, clearing, binding budgets, positive values, optimality among affordable holdings). `values_unique` additionally assumes concavity; price uniqueness is proved only in the linear case, not for general concave `M`, and allocation uniqueness is not claimed.

## Witness and NEGATIVE

`eqm_maximises_witness`: two households, one issue, linear `M k z = z 0`, `B = 1`, `x k 0 = 1/2`, `q = 2`; `eqm_maximises` applied by name. `eqm_maximises_hhom_drop_NEGATIVE`: same budgets, allocation and price with affine `M k z = 1 + ![10, 1] k * z 0`; `hB`, the equilibrium, feasibility and positivity retained, `hhom` dropped, and feasible `y = (1, 0)` beats the equilibrium in the Eisenberg–Gale objective (`log 11 > log 9`).
