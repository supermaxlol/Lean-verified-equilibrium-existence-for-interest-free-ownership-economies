# Stage B1: RecognisedReceipts — dated settlement of the compute book

**Status: PARTIAL.** Settlement is derived and dated; metering histories, admission and
dispute outcomes, contract price/penalty and buyer solvency are supplied. The buyer is assumed
to pay what settles.

## What is proved

Stage 1142 priced recognition for one undated history. This stage dates the book: a
`DatedBook` carries the metering history recorded by each date and the dispute record
(recognised, final, reversed, paid) at each date's opening. Receipts at date `t` are the
increment in settled amounts during `t` — settled job payments minus settled outage
penalties — cast once from `ℕ` through `ℤ` to `ℝ`. Receipts may be negative; they are not
clamped.

- `settledDone_eq`, `settledOutage_eq`: cumulative settled amounts are price/penalty times
  the paid done/outage count (Stage 1142 `buyer_owes`/`operator_owes` at the paid set).
- `receipts_telescope`: receipts over a horizon sum to exactly the change in net settled
  amounts.
- `settled_le_recognised`: at a reachable dispute record, settled ≤ recognised for jobs and
  outages; the gap is `receivables`, a derived quantity.
- `unrecognised_unpaid` (NEGATIVE): nothing ever recognised ⇒ receipts exactly 0 at every
  date, however much work was recorded. Unrecognised work cannot fund anything.
- `recognised_unsettled_not_cash` (NEGATIVE) and `owed_increment_eq`: recognition without
  settlement moves no cash; booking owed increments as cash overstates receipts by exactly
  the change in receivables.
- `reversal_before_payment`: a reversed job is never paid and contributes 0 to settled
  amounts; clawback after payment is not claimed.
- `false_job_funds` (NEGATIVE): a certified-and-paid job contributes exactly `price` to
  receipts whether or not it was done. Receipts-derived financeability is about settlement,
  not truth; the Stage 1143 audit condition is the separate link to truth.
- `settled_mono_paid`, `owed_mono_recog`: enlarging paid/recognised sets never lowers
  settled/owed amounts.
- `all_settled`: every recorded finished job paid ⇒ settled job receipts are `price` times
  the finished-job count.

## Built on

Stage 1142 (`useContract`, `serviceContract`, `buyer_owes`, `operator_owes`,
`nothing_unrecognised`, `more_recognised_more_owed`, `all_metered`, `certified_not_done`),
Stage 1068 `DisputeFinality` (`St`, `Reach`, `reach_inv`, `reversed_unpaid`), Stage 1100
`EventEconomy` imported for the payable/institutional-consistency interface.

## Not claimed

That histories are complete or truthful; that recognition tracks work done without the
Stage 1143 audit condition; buyer solvency or the buyer-side budget; price formation; the
purchasing power of the settlement unit; any number about a real economy.

## Next

B2 instantiates the firm budget's receipts line with this derived series, so financeability
becomes a statement about recognised-and-settled activity; subscriptions fund construction
only.
