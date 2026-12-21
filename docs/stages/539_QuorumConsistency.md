# Stage 539: QuorumConsistency

File: [`formal/QuorumConsistency.lean`](../../formal/QuorumConsistency.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Quorums that cannot contradict each other.

Stage 532 accepts an event when at least `k` of `n` attesters say yes. Here attesters may also say no, and the
event is rejected when at least `k` say no. An attester who says both is an equivocator.

(i) `no_contradiction`: if fewer than `f` attesters equivocate and `n + f < 2k`, the event is never both accepted
    and rejected. With no equivocators this is `n < 2k`, i.e. `n ≤ 2k − 1`.
(ii) `decides`: if every attester says yes or no and `n ≥ 2k − 1`, the event is accepted or rejected.
(iii) `exact_quorum`: with `n = 2k − 1`, no equivocators and everyone voting, exactly one of the two happens.
(iv) `contradiction_possible`: if `2k ≤ n`, a split of the reports accepts and rejects at once.

Note: consistency needs `n ≤ 2k − 1` and a decision needs `n ≥ 2k − 1`; both hold only at `n = 2k − 1`.

Status: PROVED counting facts. Payment by stake and slash is stage 541 (`StakeSlash`): truthful
reporting is an equilibrium, but so is coordinated false reporting. Independence of attesters is OUT OF SCOPE (an
institutional matter; see `docs/EVIDENCE_MAPPING.md`).

Four tests: `exact_quorum_witness` constructs three attesters, threshold `2` and reports yes/yes/no against no/no/yes, then applies `exact_quorum`. `exact_quorum_NEGATIVE` drops the named hypothesis `hn` (`n + 1 = 2k`): two attesters with threshold `2` and a split vote reach no decision. Composition: OPEN for the headline — `exact_quorum` combines this module's own `decides` and `no_contradiction`; stage 532 is imported but no earlier stage theorem is used. Hollow: the exactly-one-decision conclusion is derived by counting, not supplied.
