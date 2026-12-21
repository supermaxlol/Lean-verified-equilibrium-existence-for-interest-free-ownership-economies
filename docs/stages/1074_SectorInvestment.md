# Stage 1074: SectorInvestment (investment allocation across sectors)

File: [`formal/SectorInvestment.lean`](../../formal/SectorInvestment.lean) (12 audited declarations; imports Mathlib, `ContingentOwnership`, `EnergyAllocation`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `log_allocation`, `log_shares_feasible`: with log returns `w j log x j`, the split `x j = w j / (∑ w) S` is optimal and uses exactly `S`.
* `log_more_savings`: more savings raise investment in every sector.
* `linear_le_best`, `linear_best_attained` (NEGATIVE for interior splits): with linear returns a corner is optimal.

**Built on.** Stage 1045 (`share_optimal_1045`), Stage 815 (`opt_815`, `shadow_815`, `exchange_815`).

* `log_allocation_composition` (fix-brief alias round, PARTIAL integration): `log_allocation` composed with Stage 815's `opt_exists` (`opt_815`), applied in the proof; qualified `#print axioms` lines were also added for the four aliases. The witness is one sector (weight `1`, savings `1`, capacity `2`, energy budget `2`); the NEGATIVE drops the named hypothesis `hE` (`0 ≤ E`): budget `-1` admits no feasible allocation. `share_optimal_1045` is already applied inside `log_allocation`; `shadow_815` and `exchange_815` remain aliases not used in proofs.

Status: the formal header states no PROVED/PARTIAL label (returns taken
as given, not produced by an equilibrium of the sectors, not claimed; the
composition is labelled PARTIAL integration in-file). Label mismatch
flagged: this note previously said **PROVED**, which has no counterpart in
the formal header; no label is upgraded or asserted beyond the header.
Witness and NEGATIVE were already in-file
(`log_allocation_composition_witness`, applying
`log_allocation_composition` by name at one sector, weight `1`, savings
`1`, capacity `2`, energy budget `2`, and
`log_allocation_composition_NEGATIVE`, dropping the named hypothesis `hE`
while `hcap` still holds), so this round changed only this note (label
alignment; count verified 12).

## Not claimed

Returns produced by an equilibrium of the sectors.
