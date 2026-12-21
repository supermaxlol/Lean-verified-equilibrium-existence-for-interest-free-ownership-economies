# Stage 1315 — Data checklist

Label: **DOC** (documentation, not Lean). No formal module, no
theorem, no declaration; this stage consumes its number as a stage
note only and is labelled DOC in every count. Milestone 10,
calibration bridge: Stages 1309–1314 state the restricted model's
predictions, sign regions, and identification limits; this note
records which Dhaka land and listed-firm series would test which
prediction, what is in hand, and what is missing.

Boundary, restated from Stage 1099: data and simulation sit
outside the library and no number counts as proved. Nothing in
this note is a Lean result. Anything empirical stated here is a
data statement attributed to its holder, never a theorem; where
no holder has confirmed a series, the entry is marked
**to-confirm** and asserts nothing about existence, coverage, or
quality. Candidate sources are named as places to ask, not as
holdings.

## Predictions to be tested (Stages 1310–1312)

Each prediction is a signed statement on a Stage 1309 observable,
valid only inside its Stage 1314 sign region, and each carries
the Stage 1313 identification caveat: the observable vector alone
does not identify the regime (R0 ownership/profit-sharing with
low audits and R1 debt with binding collateral generate the same
vector), so every test below needs at least one separator series
alongside the headline series.

### P1 — Collateral (Stage 1310, region Stage 1314)

Investment of zero-land and low-land operators decreases in the
pledgeability requirement: strictly on the binding region
(required collateral binds against desired investment), flat off
it, kink at the boundary. Observable: investment rate
(investment over output, flow over the same period), split by
operator land holding; land share of collateral (share, stock at
date) as the requirement-side measure.

Series that would test it:

- Firm/operator-level investment (capital expenditure) and
  output or sales, with land owned recorded separately from
  other fixed assets — listed-firm financial statements are the
  candidate source for the listed segment; unlisted operators
  need a survey or administrative source. Coverage of either:
  to-confirm.
- Loan-level or firm-level borrowing with collateral composition:
  how much of each loan is secured on land, and the lender's
  required collateral ratio or loan-to-value limit. Candidate
  sources: lender disclosures, credit-registry or central-bank
  returns. Existence and access: to-confirm.
- Land holdings by operator, including a genuine zero-land
  group; without the zero/low-land split the prediction is
  untestable, since the sign is stated for that group.
  To-confirm.

### P2 — Concentration (Stage 1311, region Stage 1314)

Top ownership share rises with the lender–borrower return gap:
strictly for interior initial shares, flat at share boundaries,
capped where a share floor binds (Stage 1262). Observables: top
share and Herfindahl index of ownership claims (shares/index,
stock at date); return gap from lender return (interest and fee
income over loan book) against borrower return on capital.

Series that would test it:

- Shareholding structure of listed firms over time: largest
  holder share and the full holder distribution needed for the
  Herfindahl index, at a fixed date each period. Candidate
  source: exchange filings / annual reports. Depth of history
  and holder-identity consistency: to-confirm.
- Lender returns: interest income and loan-book size for the
  lenders to the same firms, or a market lending rate series if
  firm-matched lender data is unavailable. To-confirm.
- Borrower returns: return on capital or operating return for
  the same firms and periods, defined once and held fixed.
  To-confirm.
- Caveat carried into the test design (Stage 1311 NEGATIVE):
  rising concentration also occurs under R0 with unequal
  patience, so a rising top share alone does not identify debt
  as the cause; the test is the co-movement with the return
  gap, plus a separator (interest payments exist only in R1).

### P3 — Revaluation (Stage 1312, region Stage 1314)

Land revaluation raises borrowing capacity and investment in R1
only where pledgeability binds; where it does not bind the
response is exactly zero. A null response to revaluation is
consistent with non-binding pledgeability; it is equally
consistent with no debt market and with binding constraint plus
zero investment demand (Stage 1312 NEGATIVE), so the null
selects among none of them without binding-status data.

Series that would test it:

- Land values: transaction prices or assessed values for Dhaka
  land, by location and period, with revaluation events dated.
  Candidate sources: registration records, valuation/assessment
  rolls, published land-price series. Existence, frequency, and
  whether values are transaction or assessed: to-confirm.
- Borrowing and investment of land-holding firms around
  revaluation dates, split by whether the collateral constraint
  bound before the revaluation (loan at or near the
  collateral limit). The split is the test; the pooled response
  is not. To-confirm.
- Collateral limits actually applied (required ratio /
  loan-to-value cap) over the same window, so a limit change is
  not read as a revaluation response. To-confirm.

## Separator series (Stage 1313)

These break the R0/R1 fibre; at least one is required beside
each headline test above. Stage 1313 proves each differs across
the indistinguishable pair; whether any is measurable in Dhaka
data is to-confirm in every case.

- Audit/verification expenditure and audit rate (R0 with low
  audits vs R1): who pays for output verification, and how
  often. Candidate source: firm accounts / lender monitoring
  costs. To-confirm.
- Interest payments (exist only in R1): firm-level interest
  expense, already a standard accounts line for listed firms;
  coverage to-confirm.
- Contractual default events (exist only in R1): default /
  classified-loan events matched to borrowers, distinguished
  from generic failure or exit, which both regimes admit.
  To-confirm.
- Collateral composition of loans: land share of security
  taken, per loan or per firm. To-confirm.
- Revaluation response interacted with binding status (P3
  split above). To-confirm.

## In hand vs missing

In hand, confirmed: nothing is recorded here as in hand. No
series above has a confirmed holder, coverage, or licence in
this note; the Dhaka revaluation null result referenced in
Stage 1312 is a stated empirical claim from the roadmap, carried
as consistent-with, and its underlying series is itself an item
to-confirm (source, sample, dates, definition of borrowing
response).

Missing, in order of blocking severity:

1. Binding-status data (loan against collateral limit) — blocks
   P1's kink and P3's split, the two sharpest tests.
2. Zero/low-land operator investment — blocks P1 as stated;
   listed-firm data alone may contain no zero-land group.
3. Holder-level shareholding history — blocks P2's Herfindahl
   leg; largest-holder share alone tests only half of it.
4. Dated land revaluation events with pre/post borrowing —
   blocks P3.
5. Audit/verification expenditure — the separator with no
   standard accounts line; without it or another separator,
   regime identification fails by Stage 1313 regardless of
   sample size (more of the same observables does not help).

Each item moves from missing to in-hand only when a holder
confirms: series definition, unit, frequency, coverage
(firms/periods), access terms, and known breaks. Until then it
stays to-confirm and Stage 1316 records the prediction as
untested.

## Frequency and units (matching Stage 1309)

- Land share of collateral: share, stock at a stated date.
  Loan-book snapshots must not be averaged with flows.
- Investment rate: share of period output, flow over the same
  period for numerator and denominator; annual accounts imply
  annual frequency unless interim reports are used, and the
  choice must be fixed before looking at signs.
- Top share / Herfindahl: share/index in [0, 1], stock at a
  stated date; holder set definition (free float included or
  not, related holders merged or not) fixed in advance.
- Default rate: probability mass over a stated horizon;
  contractual default events counted separately from the
  failure/default mass both regimes admit.
- All observables are ratios: scale-invariant by Stage 1309, so
  currency units and economy size cancel — but numerator and
  denominator must share currency, period, and population, or
  the ratio measures the mismatch, not the model quantity.

## Measurement traps

- Revaluation timing: assessed-value changes may lag or lead
  transaction prices, and borrowing may respond to expected
  revaluation before the recorded date; event windows must be
  stated, not chosen ex post.
- Collateral composition vs loan volume: rising loan volume
  with falling land share is the opposite collateral story from
  rising volume at constant share; volume alone tests nothing
  in P1/P3.
- Top-share construction: nominee and related-party holdings,
  sponsor/director categories vs beneficial owners, and
  free-float changes move the top share without any ownership
  dynamics in the model's sense.
- Survivorship: listed-firm panels drop delisted and failed
  firms, truncating exactly the default and concentration
  tails P2 and the default observable are about.
- Binding status misread: a loan below the collateral limit may
  reflect low demand, not a slack constraint; P3's split needs
  a demand-side control or a limit-change episode, else the
  flat region and zero demand are confounded (Stage 1312
  rival hypotheses).
- Audit expenditure hidden in overheads: verification cost
  booked inside general expenses understates the R0 separator
  and biases toward reading R0 as R1.
- Share rationalisation (Stage 1309 NEGATIVE): a constant
  observed share is rationalised by setting the taste weight
  equal to it and identifies nothing alone; share series enter
  only as part of a signed prediction with its region.

## Status hand-off to Stage 1316

For each of P1–P3 this note supplies the data-series column;
Stage 1316 adds prediction, stage, sign, and status (untested /
consistent / inconsistent). On the confirmations recorded here,
all three stand at **untested**: no series is yet confirmed in
hand, and consistency claims wait on the separator and
binding-status items above. Consistent, when reached, is not
confirmed (Stages 1312–1313).

## Backfill audit (routine, note only)

Label before and after: **DOC**. There is no formal module and
no headline theorem for this stage, so no witness/NEGATIVE pair
is added or invented here; declaration count for this stage is
0. Nothing in this note was compiled in this backfill round,
because there is no Lean content to compile.
