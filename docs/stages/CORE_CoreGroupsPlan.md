# Groups that plan together

Module: `CoreGroupsPlan.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

In the core every household plans alone. A ballot asks each member of a coalition about its own plan (`VInf.Gains`), and a group can
leave with its claims (`CompleteLoopGroupExit.group_exit`). Can people do better if they plan together, and pass goods and claims among
themselves after every shock?

People are alike in proportion here (any sizes, one patience, one curvature), with real risk, no last date, and financing that may shut
at most `k` times in a row, unless a line below says otherwise.

## PROVED

- `group_no_gain`, `group_not_all_ahead`: take any group, at the market's returns, wages and price of old claims. It pools what its members
  have and shares what it eats as it likes. Loans, gifts and insurance inside the group are all allowed: a member may owe the others, and
  only the group as a whole may not fall below zero claims. No such plan puts every member ahead for good. In numbers: the members' values,
  a member of size `ℓ` weighed by `ℓ ^ σ`, add up to no more than in the core, up to any `ε` from some date on. `own_plan`: the
  core's own plans are among these plans.
- `all_no_gain`, `all_not_ahead`: now everybody together. They count what their saving does to output, to the levy and to pay. Compute is
  plentiful. If the levy's split is **`α / (α + ω)`**, capital's share over the shares of capital and labour, no joint plan puts everybody
  ahead. At that split claims and wages bear the same part of their income. It covers every way to share, whatever split goes with it, since a split only
  moves goods between people.
- `split_ballot_flat`: the ballot does not find that split. People alike in proportion have the same income under any split put to them.
- `groups_witness` (non-vacuity): yearly numbers. The tight levy with real cuts, where a cut shuts financing, and the split `33/95`.

## NEGATIVE

- `all_gain_NEGATIVE`: at any other split everybody together does gain. If claims bear less than their part at the next nodes, all save too
  much, and everybody is ahead if all save a little less at one node. If claims bear more, all save too little. The witness has it for every split
  from zero to one but `33/95`, and from every node. So the rule on the split is what matters here, and voting does not supply it.
- `less_compute_NEGATIVE`: that is about saving only. The levy is taken from output before compute is paid, so firms use a little more compute than
  leaves most to eat, at any split. A plan that also told firms how much compute to use would do better.
- `unlike_gain_NEGATIVE`: people alike in proportion are needed for the first result. A certain future, and two people of one curvature and unlike patience.
  After every date there is a later one at which the less patient one holds no claims, and both are ahead for good if the other passes goods to it there
  and gets more back at the next date. Together they eat what they eat in the core.
  That is a loan between the two. So where people differ in patience, something is lost when nobody may owe. Small
  loans in claims exist in every economy of the core (`CompleteLoopBorrowForever.small_limit_loop`). How much of the loss they take up: **OPEN**.

## Limits

- The levy's size is given and what it pays for is used up. Nothing here says whether a levy is worth its cost.
- In `all_no_gain` the joint plan keeps compute plentiful, firms choose compute for their own profit, and people work as they do in the core.
- `Tangent` and `Adds` are shown for the technology with fixed labour (`tangent_fixedL`, `adds_fixedL`). With chosen hours they are not shown here.
- `all_gain_NEGATIVE` is about a node where financing is open, and open at the next nodes. With closures around it: **OPEN**.
- A group that also plans its votes over many dates against the others, or that holds goods back to move prices against them: **OPEN**.
- What people who differ can gain together under real risk, and a rule that gives it to them: **OPEN**.
