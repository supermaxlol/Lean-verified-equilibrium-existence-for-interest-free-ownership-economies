# Stage 1075: EnterpriseOwnership (ownership and finance across enterprises)

File: [`formal/EnterpriseOwnership.lean`](../../formal/EnterpriseOwnership.lean) (6 audited declarations; imports Mathlib, `ProductiveNetwork`, `ClaimantHouseholds`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

**Results.**

* `values_exist_unique`: with a productive cross-holding matrix, gross enterprise values exist, are non-negative and unique.
* `no_double_count`: households' holdings are worth exactly total operating income.
* `gross_exceeds`: gross values sum to at least operating income.

* `no_double_col_composition`: `no_double_count` composed with Stage 776's `col_sum_776`, applied in the proof (not merely cited); witness with one enterprise, claim class and household; NEGATIVE drops claim shares summing to one (`σ = 0`) and the column sums to `0`, not `3`. PARTIAL integration: `income_kept_776` remains an alias not used in proofs.

**Built on.** Stage 1070 (network output), Stage 776 (`col_sum_776`, `income_kept_776`).

Status: **PROVED**.

## Not claimed

Trading of cross-holdings or control rights. Values are accounting values.
