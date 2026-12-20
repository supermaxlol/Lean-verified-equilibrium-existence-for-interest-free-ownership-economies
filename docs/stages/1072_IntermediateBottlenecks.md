# Stage 1072: IntermediateBottlenecks (intermediate goods, inventories and bottlenecks)

File: [`formal/IntermediateBottlenecks.lean`](../../formal/IntermediateBottlenecks.lean) (7 audited declarations; imports Mathlib, `EnergyAllocation`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `out_le`, `out_mono`, `out_attained`: fixed-proportion output is the smallest input ratio and rises with every input.
* `slack_useless`: raising a non-binding input leaves output unchanged.
* `stock_closed`, `no_stockout_iff`: the inventory in closed form, and when it never goes negative.

* `slack_bottleneck_composition`: `slack_useless` composed with Stage 815's `more_H_815`, applied in the proof; witness at `a = ![1, 1]`, `x = ![1, 10]`, slack input raised to `20`; NEGATIVE drops `hb` (`H = 1` binding) and bottleneck invariance fails. `bottleneck_815` and `more_energy_815` remain aliases not used in proofs.

**Built on.** Stage 815 (`bottleneck_815`, `more_H_815`, `more_energy_815`).

Status: **PROVED**.

## Not claimed

Substitution or an optimal inventory policy.
