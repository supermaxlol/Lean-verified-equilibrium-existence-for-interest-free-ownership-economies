# Stage 552: FailureBranch

File: [`formal/FailureBranch.lean`](../../formal/FailureBranch.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 4 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Success and failure in one period's accounts.

Stage 543 embeds the settle step into stage 524; stage 538 has the wind-down. Here each state `s` is marked as success
or failure, and the period ends with settlement in successful states and wind-down in failed ones, using the same
ownership shares.

(i) `period_total`: in every state the account total rises by the revenue if the project succeeds and is unchanged if
    it fails: nothing is created or lost in failure.
(ii) `period_ok`: on failure, every balance stays nonnegative: owners never owe more than they put in.
(iii) `owners_absorb`: on failure with assets short of outside claims, owners receive nothing back; the loss falls on
      owners first, and no household holds a claim fixed regardless of the outcome.
(iv) `xperiod_branch`: with stage 524's ownership shares (in proportion to final incomes), (i) holds state by state.

Status: PROVED as accounting. Stage 556 (`FailurePricing`) gives a one-project equilibrium that prices failure;
embedding failure pricing into stage 524 remains OPEN.

Update 2026-11-30 (reading of the 524 model, no new Lean): stage 524's economy (`EndogenousCycle.Economy`) assumes only
`0 ≤ R s j`, so projects may fail (pay zero) in any states, with any correlation and with different beliefs and risk
aversions; 524's equilibrium therefore already prices individual and correlated failure. The single exclusion is
joint failure (`hcov`: in every state some project pays), required because 524 has no cash. Stages 595–599 price joint
failure using no-interest cash, outside 524. Remaining OPEN item: add cash to 524 and drop `hcov`.

Witness/NEGATIVE backfill: `period_total_witness` applies `period_total`/`period_ok` to two households holding `4` each, claims `![1]`, shares `![1 / 2, 1 / 2]`, deposits `![1, 1]`, spend `1`, revenue `3`. `period_total_NEGATIVE` drops shares summing to `1` (`hσ`): shares `![1, 1]` make the success total rise by `9`, not `3`. Label unchanged: PROVED as accounting; embedding failure pricing into stage 524 OPEN as above.
