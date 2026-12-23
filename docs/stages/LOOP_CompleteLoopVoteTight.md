# The finite version of the complete loop

Module: `CompleteLoopVoteTight.lean`. Label: **PROVED**, with the limits named below. Author:
Shehzad Ahmed.

**Cite `hours_votes_tight`.** From conditions on technology, patience, ability, starting claims, the levy and
the voting rule, on every finite tree of shocks there is one equilibrium in which households choose
consumption, hours and claims, vote at every node on who pays the levy and on new compute capacity, the
milestone chain holds at every node, and every use of output is named. No range for capital is assumed. An
owner who never works is covered.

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
| `idle_owner_witness` | Yearly numbers with chosen hours. One household owns all claims at the start and cannot work. It works zero hours, consumes at every node, and puts the levy on labour. |
| `owners_witness` | Yearly numbers. Compute is scarce, capacity falls, a cut closes financing, and owners put the levy on labour. |
| `workers_witness` | The household that decides has more labour than claims, and puts the levy on capital. |
| `hours_accounts_witness` | With chosen hours all three accounts are positive at every node with a next date. |

**NEGATIVE.**

- `drop_one_NEGATIVE`: leave out any one of the three accounts and output is not used up.
- `CompleteLoopRepairLedger.surplus_grows_NEGATIVE`, `flat_NEGATIVE`: a levy above need piles up, and no flat levy works.
- `CompleteLoopVoteTreeOwners.no_means_NEGATIVE`: a household with neither labour nor claims leaves no equilibrium.
- `CompleteLoopNodeRange.least_output_needed_NEGATIVE`: without a least output nobody carries any claims.

**The institution's stock is no leak.** It is held in units of administration. Goods balance at every node with no
price on the stock (`VoteAt.goods`), since the levy is output turned into units at that date's cost. Units balance as
whole numbers (`step_ledger`). `vote_split` joins the two lines at one price, so valuing the stock anew changes no goods.

**Limits, in full.** The header of the module has the same list with more detail.

- The tree is finite. At the last date the institution's stock and the capacity are still there.
- The levy's size is a rule, not a vote. What a unit of administration costs is given.
- The range of the split, the voting rule and its quota are given. So is the floor of capacity, which the rent pays
  for before the vote.
- The first capital, claims, capacity and stock are given.
- A surge in costs is left out. Every other shock and every law of the shocks is covered.
- What a cut destroys is a real loss with its own term.
- Hours do not respond to the levy, to its split or to wealth.
- A voter counts its own incomes at the node and at the next nodes, and takes what others carry as given.
- Which way the vote on investment goes is not shown. The vote on the levy is settled at the first date only.
- Curvature is above one, patience is below one, and depreciation is between zero and one.
- Each household can work or starts with some claims. Nobody borrows.
- Uniqueness is not claimed, and the levels are not computed.
