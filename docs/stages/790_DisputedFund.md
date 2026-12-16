# Stage 790 — DisputedFund (claims through the dispute process, inside the funded cycle)

Status: PROVED

File: [`formal/DisputedFund.lean`](../../formal/DisputedFund.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 11 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

**Mechanism.** A claims register is part of the state. Per household it holds a status, the outstanding amount and
an "ever attested" flag. Statuses: none → filed → attested → (disputed → upheld | rejected) → paid. Each date's
evidence (filings, attestations, disputes, rulings) arrives with the shock. A claim is admitted when it is attested
and undisputed at that date, or when it has been upheld. The fund pays admitted claims pro rata up to its cap
(787). Any unpaid remainder stays outstanding, and the claim closes when nothing is left. The fund and production
side is 788.

**Proved.**
- `cstep_exists`, `cstep_pos`, `cstep_unique`: one date of the whole system is well defined, keeps every invariant
  (788's, plus amounts ≥ 0, plus every claim past `filed` was attested) and is unique.
- `paid_due_process`: a paid claim was attested and, at that date, undisputed or upheld.
- `disputed_unpaid`: a claim under open dispute is not paid.
- `no_overpay`: payment at the date plus the remaining amount is at most the previous outstanding amount, so a
  claim is never paid more than its filed amount.
- `cpath_exists_unique`: exactly one gated path of the whole system.
- `rejected_stays`, `rejected_never_paid`: once rejected, a claim stays rejected and is never paid.

**Not claimed.**
- That attestations or rulings are true (532).
- Deadlines and appeals.
- Strategic filing (685).
- Filed amounts are taken as reported, floored at 0.
