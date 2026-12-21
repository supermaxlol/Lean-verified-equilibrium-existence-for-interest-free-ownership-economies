# Stage 1053: OptimalAudit (optimal audit under a budget)

File: [`formal/OptimalAudit.lean`](../../formal/OptimalAudit.lean) (6 audited declarations; imports Mathlib, `EvidenceCost`, `ArbiterIncentives`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

Claims with gains `G i`, penalty `F`, check cost `c`, budget `B`.

**Results.**

* `deter_all_iff`: deterring every claim at least cost fits the budget exactly when `c ∑ G i / F ≤ B`.
* `budget_short` (NEGATIVE): with a smaller budget, every plan within it leaves some claim checked below its deterring rate.

* `deter_all_least_composition`: `deter_all_iff` composed with Stage 418's `least_audit_418`, applied in the proof; witness with one claim of gain `4`, `B' = 10`, `S = 100`, `q = 1/10`; NEGATIVE drops the deterrence hypothesis `hdet` (`q = 0`) and leastness fails.

**Built on.** Stage 1051, Stage 418 (`least_audit_418`).

Status: the formal header states no PROVED/PARTIAL label (which claims to leave
undeterred when the budget is short not claimed). Label mismatch flagged: this
note previously said **PROVED**, which has no counterpart in the formal header;
no label is upgraded or asserted beyond the header. Witness and NEGATIVE were
already in-file (`deter_all_least_composition_witness`,
`deter_all_least_composition_NEGATIVE`), so this round changed only this note
(label alignment; count verified 6).

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Which claims to leave undeterred.
