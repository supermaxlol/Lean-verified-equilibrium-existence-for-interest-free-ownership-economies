# Stage 532: EvidenceInterface

Status: PARTIAL (definitional interface; NEGATIVE scope only)

File: [`formal/EvidenceInterface.lean`](../../formal/EvidenceInterface.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **PARTIAL**, under the assumptions below. No theorem here shows a threshold must err under a stated attester model; that is OPEN.

Where outside facts enter.

Settlement never reads the world directly. It reads attestations: each of `n` attesters reports whether an event
happened, and the rule accepts the event when at least `k` report yes.

(i) `reads_only_reports`: two worlds with the same reports settle the same way. Settlement depends on reports, not on
    what happened; no proof here shows that an event happened.
(ii) `false_reports_settle`: if enough attesters report an event that did not happen, the rule accepts it. The
     software cannot detect this.
(iii) `honest_accepts`: if the event happened and at least `k` attesters report truthfully, it is accepted.
(iv) `few_liars_reject`: if the event did not happen and fewer than `k` attesters report falsely, it is rejected.
(v) `threshold_trade`: no threshold avoids both errors whatever the attesters do.

Limits: honesty of attesters is an assumption about people and institutions, not something proved. Legal, Shariah or
social legitimacy is outside this model. See `docs/EVIDENCE_MAPPING.md`.

Four tests: `threshold_trade_witness` constructs three attesters with threshold `2`, then applies `threshold_trade`. `threshold_trade_NEGATIVE` drops the named hypothesis `hkn` (threshold at most the number of attesters): with threshold `4` even unanimous yes is rejected. Composition: OPEN — this module imports only Mathlib, so no earlier stage theorem is used. Hollow: acceptance is computed from the report count, not supplied.
