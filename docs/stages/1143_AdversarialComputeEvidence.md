# Stage 1143: AdversarialComputeEvidence (adversarial compute evidence)

File: [`formal/AdversarialComputeEvidence.lean`](../../formal/AdversarialComputeEvidence.lean) (10 audited declarations; imports `ComputeEventStateContracts`, `TruthfulReporting`, `OptimalAudit`, `CorrelatedAttesters`, `AppealsCorrection`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PARTIAL**. Corollary bundle. Arithmetic and probability formulas only. Collusion and falsity of a job are not modelled in the threshold theorem.

**Results.**

* Setting: Stage 1142 showed a certified job is paid whether or not it was done. Here an operator may report jobs it did not run, meters may fail together, and buyers may appeal.
* `false_job_unprofitable`: with audit probability `a` and fine `F`, a false job gains `price - aF ≤ 0` once `price ≤ aF` (Stage 1052).
* `underaudit_profits` (NEGATIVE): when `aF < price` every false job gains `price - aF > 0`, so false jobs gain without bound.
* `audit_budget_sum_form`, `budget_short_someone_cheats` (NEGATIVE): deterring every operator fits a budget `B` exactly when `c ΣG/F ≤ B`; with less, every audit plan leaves some operator below its deterring rate (Stage 1053).
* `independent_meters`: with `n` independent meters of error `e < 1`, the chance all fail tends to zero (Stage 1055).
* `common_mode_floor` (NEGATIVE): with a common failure of probability `c`, the chance all fail is `c + (1 - c)eⁿ`, which tends to `c`, not zero. More meters of the same kind do not remove it.
* `appeals_clear_errors`: with independent appeal rounds of error `e₂ < 1`, expected wrong payments tend to zero (Stage 1056).
* `authorised_threshold_admits_and_pays` (NEGATIVE): `k` colluding authorised attesters get an undone job recognised and paid (Stages 1062, 1142).

* `false_job_unprofitable_witness`: witness applying `false_job_unprofitable` by name at price `6`, audit probability `a = 1 / 2`, fine `F = 20` (expected fine `10` covers the price); `false_job_unprofitable_NEGATIVE_dropping_h` (NEGATIVE) is the same audit probability and fine with price `12`, dropping the single named hypothesis `h : price ≤ a * F`: the false job gains `2 > 0`, so the conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1052 (`slash_truthful`), Stage 1053 (`deter_all_iff`, `budget_short`), Stage 1055 (`all_wrong_vanishes`), Stage 1056 (`rounds_error`, `rounds_vanish`), Stage 1062 (`false_recognised`), Stage 1142 (`certified_not_done`).


## Not claimed

That real fines can be collected. Any number about real meters.

## Batch F hollow audit

PARTIAL corollary bundle. Audit, budget, meter and appeal formulas are cited arithmetic or probability legs. Collusion and job falsity are not modelled in the threshold result.
