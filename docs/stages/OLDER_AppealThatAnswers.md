# An appeal that must answer: duty, deadline and capacity

Module: `AppealThatAnswers.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

Stage 1843 calls an appeal meaningful when seven conditions hold. Its sixth, that some
outcome is a reversal or a return, is true of every appeal, and its theorem on reversal
assumes that the new decision approves. Stage 1840 does not say which outcome a reviewer
owes, and Stage 1841 does not say what follows when no answer comes. This file adds the
duty, the default and the cost of capacity. The appeal, the gate and the outcomes are
those of the stages.

## Results

- `answer_follows_rule` (**PROVED**): a reviewer who gives the outcome owed leaves the
  decision that the rule gives on the corrected evidence, whatever was decided before.
- `wrong_denial_reversed` (**PROVED**): when the corrected quantity is the one in the
  world, and it covers the claim, the answer is an approval. Nothing about the answer
  is assumed.
- `right_denial_stands` (**PROVED**): when it does not cover the claim, the denial stays.
- `by_the_deadline` (**PROVED**): with the rule as the default, the decision after the
  deadline is the one the rule gives, whenever the reviewer acts, or if never.
- `capacity_iff` (**PROVED**): the queue of appeals stays bounded exactly when the
  budget pays for as many reviews at each date as there are new appeals.

## Witness and NEGATIVE

- `appeal_witness`: the appeal of the common path is answered with an approval by date
  43, even with no reviewer.
- `free_choice_NEGATIVE`: every condition of Stage 1843 holds, the corrected evidence
  meets the rule, and the reviewer upholds the denial.
- `silent_reviewer_NEGATIVE`: without a default a reviewer who never acts keeps a wrong
  denial for ever.
- `short_budget_NEGATIVE`: a budget one review short leaves more waiting than any
  number one names.

## Limits

- The rule is the one in force. Whether it is a good rule is not at issue.
- What the world holds must be observed. An appeal repairs a wrong record, not a
  wrong observation that nobody contests.
- One budget and equal cost for each review.

## Older gaps this bears on

Some are settled here and some only in part. `docs/OLDER_GAPS.csv` says which, row by row.

- 1816 and 1840: the outcome owed.
- 1841: a reviewer who is late or silent.
- 1843: reversal without assuming it, and the sixth condition, which every appeal meets.
- 1911 and 2031: time, capacity and cost.

The older statements and their labels are unchanged. This result stands beside them.
