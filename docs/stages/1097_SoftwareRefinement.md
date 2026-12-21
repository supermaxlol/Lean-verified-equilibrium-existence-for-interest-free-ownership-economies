# Stage 1097: SoftwareRefinement (refinement from specification to executable code)

File: [`formal/SoftwareRefinement.lean`](../../formal/SoftwareRefinement.lean) (8 audited declarations; imports Mathlib, `FinancingClaims`, `GovernanceComparison`). Not compiled in this backfill round; no CI verdict in evidence.

**Results.**

* `wfAcc_eq`, `wfImpl_eq`: the tail-recursive waterfall equals the specification `waterfall` from Stage 1067.
* `wfImpl_sum`, `wfImpl_senior`: the implementation pays `min P (∑ c)` in total and pays senior claims first.
* `wf_example`: a checked example, `wfImpl 10 [4, 5, 3] = [4, 5, 1]`.
* `mixQ_refines`: the rational payout rule agrees with the real rule of Stage 1088 after casting.
* `witness_wfImpl_refinement`: witness applying `wfImpl_senior` by name with pool `3`, senior claim `5` and junior claims `[4, 5]` (juniors receive nothing), and `wfImpl_eq` by name on `wfImpl 10 [4, 5, 3]`; `wfImpl_senior_NEGATIVE` drops the single named hypothesis `h` (`min P c < c`) in the same model with senior claim `2`, where `1` remains for the juniors and they do not all receive `0`.

**Built on.** Stage 1067 (`waterfall`), Stage 1088 (`mix`).

Status: **PROVED**. For two functions only. The waterfall implementation and rational payout rule refine their specifications. Runtime worker, database adapter and compiler correctness are tested, not proved.

## Not claimed

That the runtime worker or the SQLite adapter refines the specification. They are tested, not proved.
