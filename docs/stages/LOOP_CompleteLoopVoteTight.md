# Votes, with every use of output named

Module: `CompleteLoopVoteTight.lean`. Label: **PROVED**, with the gaps named below. Author:
Shehzad Ahmed.

The milestone chain with votes on every finite tree of shocks, joined to the account of the levy. Three
leaks are closed in one economy: a levy above what the institution needs, compute whose price is above
what it costs, and a part of output that is paid to nobody.

| Result | Content |
| --- | --- |
| `votes_tight` | Existence from primitives, with a levy of one administration while financing is open and two after a failure. Votes set who pays it and how much is invested in compute capacity. |
| `hours_votes_tight` | The same when households choose their hours. |
| `vote_split` | Settlement at a node: what households use, capital carried out, investment, compute's running cost, administration paid, the stock carried on, and what a cut destroyed. Nothing is left over. |
| `vote_last` | The last date: no levy, nothing carried out, nothing left over. |
| `root_split` | Who votes the levy onto whom at the first date. |
| `owners_witness` | Yearly numbers. Compute is scarce, capacity falls, a cut closes financing, and owners put the levy on labour. |
| `workers_witness` | The household that decides has more labour than claims, and puts the levy on capital. |
| `hours_accounts_witness` | With chosen hours all three accounts are positive at every node with a next date. |

**NEGATIVE.** `drop_one_NEGATIVE`: leave out any one of the three accounts and output is not used up.

**Remaining gaps.**

- The tree is finite. At the last date the institution's stock and the capacity are still there.
- A surge in costs is left out. What a cut destroys is a real loss with its own term.
- The levy's size is a rule, not a vote. What a unit of administration costs is given.
- Which way the vote on investment goes is not shown.
- Curvature is above one, every household starts with some labour or some claims, wealth does not change
  hours, and uniqueness is not claimed.
