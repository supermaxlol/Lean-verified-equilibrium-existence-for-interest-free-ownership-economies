# Stage 668: the Inada argument for the mixed Fisher market (closes 661's "risk aversion below one" item)

Status: PARTIAL

Scope check: Claims to close the CRRA risk-aversion-below-one item, but the CRRA instance of CEI is paper only. The claims below are limited to what the Lean states.


File: [`formal/InadaFisher.lean`](../../formal/InadaFisher.lean). Axiom audits: 4 qualified `#print axioms` (`InadaFisher.max_inP`, `InadaFisher.equilibrium`, `InadaFisher.equilibrium_witness`, `InadaFisher.equilibrium_hB_drop_NEGATIVE`); `evidence/axioms/InadaFisher.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile verdict was obtained in the backfill round. The helper `linearCEI` carries no separate audit.

**The gap.** 661 assumed supergradients and directional derivatives at every holding of positive value. With CRRA risk aversion below one, this fails. A holding can have positive value but pay nothing in a state the household thinks possible, and there the marginal value is infinite.

**The fix.** Smoothness is now required only on a set P_k (positive wealth in every believed state). Outside P_k we assume the Inada property instead: some unheld issue has infinite marginal value.

- **(i) `max_inP`.** Every Eisenberg–Gale maximiser lies in P_k for every household k. Suppose not, and take k's Inada issue j.
  - *Spare supply of j:* give some to k, and the objective rises.
  - *No spare supply:* some i ≠ k holds a > 0 of j. Move t·a of it to k.
    - By concavity, M_i falls by at most the factor 1 − t, so the log loss is at most 2B_i·t.
    - k's log value rises faster than any multiple of t (Inada plus continuity).
    - Either way the maximiser is contradicted.
- **(ii) `euler_loc`, `transfer`, `unsold`.** These are 661's first-order conditions, now using derivatives only at the maximiser.
- **(iii) `equilibrium`.** 661's conclusions hold under the weaker hypotheses: markets clear, prices are positive, budgets bind, and holdings are optimal.

**CRRA instance (on paper):** P_k is holdings with positive wealth in every state of positive belief. Concavity comes from 660 `M_concave`. At zero wealth in a believed state s, any issue paying in s is unheld, and M(z + t·e_j) − M(z) ≥ c·t^(1−γ). So the slope is at least c·t^(−γ), which tends to infinity.

Limits (actual): `equilibrium` assumes the abstract `CEI` package — continuity, homogeneity and concavity of `M k`, supergradient and directional derivatives only on `P k`, and the Inada property outside `P k` — plus positive budgets (`hB`) and valuedness (`hvalued`, some household has positive gradient for each issue at every feasible allocation in `P`). The CRRA instance of `CEI`, including its Inada property, is paper only, so the stage remains PARTIAL.

## Witness and NEGATIVE

`equilibrium_witness`: one household and one issue (`Fin 1`), linear `M k z = z 0`, gradient `1`, `P k` the feasible holdings of positive value, `B = 1`; `equilibrium` applied by name. In this model every feasible holding of positive value already lies in `P k`, so the `inada` field is vacuous and the witness does not exercise the Inada boundary. `equilibrium_hB_drop_NEGATIVE`: same `CEI` model and valuedness with `B = 0`; `hB` dropped, and clearing plus positive prices contradict the zero budget, so no equilibrium exists.
