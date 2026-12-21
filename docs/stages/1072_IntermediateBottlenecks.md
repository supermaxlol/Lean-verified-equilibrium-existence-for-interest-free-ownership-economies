# Stage 1072: IntermediateBottlenecks (intermediate goods, inventories and bottlenecks)

File: [`formal/IntermediateBottlenecks.lean`](../../formal/IntermediateBottlenecks.lean) (7 audited declarations; imports Mathlib, `EnergyAllocation`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `out_le`, `out_mono`, `out_attained`: fixed-proportion output is the smallest input ratio and rises with every input.
* `slack_useless`: raising a non-binding input leaves output unchanged.
* `stock_closed`, `no_stockout_iff`: the inventory in closed form, and when it never goes negative.

* `slack_bottleneck_composition`: `slack_useless` composed with Stage 815's `more_H_815`, applied in the proof; witness at `a = ![1, 1]`, `x = ![1, 10]`, slack input raised to `20`; NEGATIVE drops `hb` (`H = 1` binding) and bottleneck invariance fails. `bottleneck_815` and `more_energy_815` remain aliases not used in proofs.

**Built on.** Stage 815 (`bottleneck_815`, `more_H_815`, `more_energy_815`).

Status: the formal header states no PROVED/PARTIAL label (fixed
proportions, no substitution and no optimal inventory policy not claimed).
Label mismatch flagged: this note previously said **PROVED**, which has no
counterpart in the formal header; no label is upgraded or asserted beyond
the header.
Witness and NEGATIVE were already in-file
(`slack_bottleneck_composition_witness`, applying
`slack_bottleneck_composition` by name at `a = ![1, 1]`, `x = ![1, 10]`,
slack input `k = 1` raised to `20`, and
`slack_bottleneck_composition_NEGATIVE`, dropping the named hypothesis
`hb` while `hH` (`1 ≤ 10`) still holds), so this round changed only this
note (label alignment; count verified 7).

## Not claimed

Substitution or an optimal inventory policy.
