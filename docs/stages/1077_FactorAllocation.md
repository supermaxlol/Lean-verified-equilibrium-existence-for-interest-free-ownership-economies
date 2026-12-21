# Stage 1077: FactorAllocation (allocation across energy, land, labour and capital)

File: [`formal/FactorAllocation.lean`](../../formal/FactorAllocation.lean) (10 audited declarations; imports Mathlib, `ContingentOwnership`, `EnergyAllocation`, `LabourEquilibrium`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `factor_optimal`: with Cobb-Douglas output and factor prices `p i`, buying `α i / (∑ α) B / p i` of each factor is optimal.
* `factor_cost_shares`, `factor_budget`: spending shares are `α i / ∑ α` at any prices, and the bundle costs exactly `B`.

**Built on.** Stage 1045 (`share_optimal_1045`), Stage 815 (`energy_opt_815`, `energy_shadow_815`), Stage 1006 (`labour_1006`).

* `factor_optimal_composition` (fix-brief alias round, PARTIAL integration): `factor_optimal` and `factor_budget` composed with Stage 815's `opt_exists` (`energy_opt_815`), applied in the proof; qualified `#print axioms` lines were also added for the four aliases. The witness is one factor with weight, price, quantity, cap and value all `1` and budgets `B = E = 1`; the NEGATIVE drops the named hypothesis `hα` (`∀ i, 0 < α i`): weight `0` makes the cost-share bundle cost `0`, not the budget `1`. The target of `share_optimal_1045` is already applied inside `factor_optimal` under its original name; `energy_shadow_815` and `labour_1006` remain aliases not used in proofs.

Status: the formal header states no PROVED/PARTIAL label (factor prices given, not cleared; constant returns not assumed or used; the composition is labelled PARTIAL integration in-file). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. Witness and NEGATIVE were already in-file (`factor_optimal_composition_witness`, applying `factor_optimal_composition` by name at one factor, all parameters `1`, budgets `B = E = 1`, and `factor_optimal_composition_NEGATIVE`, dropping the named hypothesis `hα` while price, quantity and budget hypotheses still hold), so this round changed only this note (label alignment; count verified 10).

## Not claimed

Factor prices that clear markets; here they are given.
