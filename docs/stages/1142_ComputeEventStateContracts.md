# Stage 1142: ComputeEventStateContracts (compute jobs as ESC events, states and rights)

File: [`formal/ComputeEventStateContracts.lean`](../../formal/ComputeEventStateContracts.lean) (10 audited declarations; imports `EventsToStates`, `ComputeLifecycleFinance`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PROVED**. Stated contracts only. Truth of recognised jobs needs the honesty bound.

**Results.**

* Setting: a finished job and an outage are ESC events (`JobKind`). The buyer's `useContract` pays the operator `price` per recognised finished job; the `serviceContract` pays the buyer `penalty` per recognised outage.
* `buyer_owes`, `operator_owes`: each contract owes its amount times the number of recognised trigger events (Stage 1064 `duty_contract`).
* `nothing_unrecognised`: with nothing recognised, nothing is owed. Settlement reads recognition, not metering.
* `more_recognised_more_owed`: recognising more events never lowers what is owed (Stage 1069).
* `all_metered`: when every recorded finished job is recognised, the buyer owes `price` times the number of finished jobs.
* `recognised_job_done`: if honest attesters report the truth and fewer than `k` authorised attesters are dishonest, a recognised job was done (Stage 1062).
* `certified_not_done` (NEGATIVE): an on-time authorised quorum gets a job recognised whether or not it was done, and the buyer then owes `price` for it. Certified is not true.
* `reach_consistent`: at any reachable dispute state, what is paid on the compute book is at most what is final, which is at most what is recognised (Stage 1100).

* `all_metered_witness`: witness applying `all_metered` by name with buyer `0`, operator `1`, price `7`, one finished job (identifier `1`) and recognised set `{1}`: the buyer owes `7`; `all_metered_NEGATIVE_dropping_hall` (NEGATIVE) is the same contract and history with recognised set `∅`, dropping the single named hypothesis `hall : ∀ e ∈ h, e.kind = .done → e.id ∈ R`: nothing is recognised and the buyer owes `0`, so the conclusion fails. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1060 (`Event`, `Contract`, `triggered`), Stage 1064 (`duty_contract`), Stage 1069 (`total_mono`), Stage 1062 (`honest_quorum_true`, `false_recognised`), Stage 1100 (`institutional_consistent`), Stage 1101.


## Not claimed

That attesters are honest. How a real metering system produces reports.
