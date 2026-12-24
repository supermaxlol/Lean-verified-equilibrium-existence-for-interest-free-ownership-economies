# The complete loop in which the vote on the levy moves hours, with no last date

Module: `CompleteLoopHoursVoteJoin.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

The theorem to cite is `hours_loop`. For any levy rule whose levies cost at most `lbar` of output and whose closures come at most
`k` in a row, with every shock possible after every history, there are plans with all of `LoopI`:

- consumption, hours and claims that catch up with every rival plan;
- votes on the split of the levy and on new compute that no decisive coalition can beat, with hours, output and rent read at
  each split a voter compares;
- events, evidence, recognition, financing and governance at every node;
- settlement with every use of output named: what households use with the cost of their work, capital carried out, investment in
  compute, running compute, the administration paid, the stock carried on, and what a cut destroyed.

`tight_loop` is the instance for the tight rule.

Witnesses at yearly numbers: `year_loop` for any wear of compute, and `fast_witness`, where compute loses a third a year and all
of it is in use at every date. In `owner_loop` the second household owns all claims at the start and never works. It votes on the
levy that moves the hours of the other one.

NEGATIVE: `slow_wear_NEGATIVE`. When compute loses 4% a year or less, against 8% for capital, and a repair fails at the first
date, every vote equilibrium of the economy with no rule on use has more compute at the second date than firms would want under the
heaviest levy on wages. So the scarcity that `split_votes` gives fails without the condition on wear. Under a lighter levy firms
may still want all of it, so this does not show that compute is idle there. With the rule on use an equilibrium exists and
compute does stand idle in it. The economy differs from that of `year_loop` in its first compute, its levy and its closures.
`idle_next` is the general form. `no_means_hours_NEGATIVE`: with a household that has neither work nor claims there is no vote
equilibrium.

Limits: at least one household can work. One that never works starts with some claims and has `β (1 - δ) ^ (1 - σ) < 1`. Firms use at most the compute they would want under the heaviest levy on wages, and nobody may
build beyond that. Between a loss of 4.2% and a third a year, whether compute is ever idle at yearly numbers is not settled.
Which split wins is not computed. The levy's size is a rule. Uniqueness is not claimed.
The quota is at least one half, the weights of the votes are continuous in the claims, and the largest levies on claims and on
wages are below the shares of capital and labour. The institution starts viable.
An economy in which a lasting jump in costs can happen is not covered, since every shock can come again. With at most `N` such jumps
along each history they are in `CompleteLoopRepairLasting`, where the vote on the levy leaves hours alone. The two are not joined. The full list is in the file.
