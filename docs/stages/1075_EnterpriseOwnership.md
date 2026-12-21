# Stage 1075: EnterpriseOwnership (ownership and finance across enterprises)

File: [`formal/EnterpriseOwnership.lean`](../../formal/EnterpriseOwnership.lean) (6 audited declarations; imports Mathlib, `ProductiveNetwork`, `ClaimantHouseholds`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `values_exist_unique`: with a productive cross-holding matrix, gross enterprise values exist, are non-negative and unique.
* `no_double_count`: households' holdings are worth exactly total operating income.
* `gross_exceeds`: gross values sum to at least operating income.

* `no_double_col_composition`: `no_double_count` composed with Stage 776's `col_sum_776`, applied in the proof (not merely cited); witness with one enterprise, claim class and household; NEGATIVE drops claim shares summing to one (`σ = 0`) and the column sums to `0`, not `3`. PARTIAL integration: `income_kept_776` remains an alias not used in proofs.

**Built on.** Stage 1070 (network output), Stage 776 (`col_sum_776`, `income_kept_776`).

Status: the formal header states no PROVED/PARTIAL label (no trading of
the cross-holdings and no control rights claimed; values are accounting
values; the composition is labelled PARTIAL integration in-file). Label
mismatch flagged: this note previously said **PROVED**, which has no
counterpart in the formal header; no label is upgraded or asserted beyond
the header.
Witness and NEGATIVE were already in-file
(`no_double_col_composition_witness`, applying
`no_double_col_composition` by name at one enterprise, claim class and
household with `C = 0`, `V = y = 1`, `σ = 1`, `H = 3`, and
`no_double_col_composition_NEGATIVE`, dropping the named hypothesis `hσ1`
with `σ = 0`), so this round changed only this note (label alignment;
count verified 6).

## Not claimed

Trading of cross-holdings or control rights. Values are accounting values.
