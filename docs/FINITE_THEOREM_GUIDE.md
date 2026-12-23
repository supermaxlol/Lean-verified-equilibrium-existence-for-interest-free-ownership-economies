# The finite theorem, in plain terms

Two results are proved. On any finite tree of shocks, an equilibrium exists where households vote on who pays the levy and on new compute capacity. In the second result, households also choose their hours, and the labour market clears at every node. (CompleteLoopVoteTight.lean:21-25; CompleteLoopVoteTreeHours.lean:18-29)

## What is assumed

**People.** Households differ in patience, risk aversion above log utility, efficiency and labour share. Everyone has some labour and positive efficiency. Initial claims are nonnegative and sum to one. Wealth does not change hours. (CompleteLoopVoteTreeHours.lean:80-103)

**Technology.** Capital and compute capacity both wear out. Capacity costs a positive amount per unit and earns rent when scarce. The levy bound must be small enough against capital's share and against net pay, so neither side is taxed past what it earns. (CompleteLoopVoteTreeHours.lean:85-101)

**Shocks.** The tree is finite, with given probabilities that are nonnegative and sum to one at each node. No shock is a cost surge. A budget cut can close financing. (CompleteLoopVoteTight.lean:341-343)

**Institution.** The institution starts viable, holding at most one administration of stock. The levy is one administration while financing is open, two after a failure, and zero at the last date, because a levy then would buy a later date that never comes. Its size is a fixed rule, not a vote. Twice the administration cost, as a share of output, must fit inside the levy bound. (CompleteLoopVoteTight.lean:21-24, 61-63, 90-92, 341-343)

**Voting.** Votes go by claims, weights move continuously with claims, and winning needs at least half. Only the split of the levy between labour and capital, inside given bounds, and investment in capacity are voted. (CompleteLoopVoteTreeHours.lean:92-94, 102-103; CompleteLoopVoteTight.lean:61-63)

## What is proved

For every finite tree and every length, there is a plan and claims such that households hold best plans against the risk, claims add up, no ballot is beaten, and the full institutional chain holds at every node. Capital stays between one floor and one top that serve every law and every length, and capacity stays above one positive floor. The institution stock never exceeds one administration. With chosen hours, no better consumption, hours and claims plan exists. (CompleteLoopVoteTight.lean:327-345, 352-368)

At the first date, a household holding over half the claims decides the split. If its claim share exceeds its labour share, labour pays as much as the bounds allow. If its labour share is larger, capital pays. (CompleteLoopVoteTight.lean:35-37, 400-407)

## Where each unit of output goes

Before the last date, seven uses equal three sources, with nothing left over. The uses are household consumption including each household's own cost of work, capital carried forward, investment in new capacity, compute running cost, administration paid, institution stock carried on, and what a budget cut destroyed. The sources are output, undepreciated capital, and stock brought in. Dropping the levy, compute or work-cost account leaves output unused, so none of the three can be removed. (CompleteLoopVoteTight.lean:26-30, 124-140, 210-223)

At the last date nothing is carried out or invested, no levy is charged, and household use plus compute running cost equals output plus capital left. (CompleteLoopVoteTight.lean:31-34, 142-147)

## The two examples

At yearly numbers, with a cut chance of one in four, votes by claims and trees of every length, the equilibrium exists, some node has financing closed, and the majority household decides who pays first. (CompleteLoopVoteTight.lean:476-488)

When one household owns all claims but has half the labour, it votes the whole levy onto labour, compute earns rent, and capacity falls to the next date. When the deciding household has more labour than claims, it votes the whole levy onto capital. (CompleteLoopVoteTight.lean:41-45, 507-522, 532-537)

## Limits

The tree is finite. Stock and capacity remain at the last date and cannot be consumed. Cost surges are left out. What a cut destroys is a real loss with its own term. The direction of the investment vote is not computed. Uniqueness is not claimed, and the numbers are an example, not fitted to data. (CompleteLoopVoteTight.lean:57-69)

Hours respond to capital, capacity and voted investment, but not to the levy or its split, because labour's part is a head charge owed by labour share whatever hours are worked. A levy collected on hours themselves is open. (CompleteLoopVoteTreeHours.lean:33-45)
