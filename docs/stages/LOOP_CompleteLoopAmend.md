# Rules that people can challenge and change

Modules: `CompleteLoopAmend.lean`, `CompleteLoopAmendMotion.lean`, `CompleteLoopAmendValue.lean`,
`CompleteLoopAmendFloor.lean`, `CompleteLoopAmendForever.lean`, `CompleteLoopAmendSize.lean`,
`CompleteLoopAmendShare.lean`, `CompleteLoopAmendSizeExact.lean`, `CompleteLoopAmendGuard.lean`. Label: **PROVED**, with the gaps named below. Author: Shehzad Ahmed.

Before this stage the size of the levy was a rule given from outside, and votes set only who pays it. Now
people may replace the rule while the economy runs.

| Result | Content |
| --- | --- |
| `amended_loop_keeps` | Any procedure that rewrites the levy rule, as often as it likes, leaves the full loop standing, inside two limits: a largest levy, and enough to cover a repair after one has failed. |
| `last_levy_falls`, `tight_levy_falls` | Voters who look only at their own dues vote down the levy one date before the end, in the core itself. |
| `no_levy_stands` | With two dates, a rule that charges nothing stands against every other. |
| `levy_worth_more` | From some length on every household is worth more with the levy than with the levy ended at the first date, in every pair of equilibria. |
| `ending_never_carries`, `unanimous_vote` | So the motion to end it fails, and a vote that is open to challenge brings the levy back. This uses the stationary voting equilibrium of Stage 1287. |
| `floor_under_any_rule` | One floor of income and consumption above zero under every procedure inside the limits. |
| `exit_always`, `exit_consumes` | Anyone may take out all their claims at any node under any allowed rule, and still consumes afterwards. |
| `voters_guard_the_limit`, `guard_witness` | With no last date, voters who compare whole economies end the levy for good at no node. |
| `size_ballot`, `levy_size_equilibrium` | The size of the levy on the ballot. The vote picks the least size on the menu, and on a menu of sizes that keep financing open after a quiet date that is the tight levy. |
| `size_exact_equilibrium` | The menu is defined by its outcome, financing open after a quiet date. Its least size is derived from the cost of repair, and that is the size the vote gives. |
| `raise_never_carries` | The upper limit: a motion that lowers nobody's dues and opens no gate never carries, even among voters who see only their own dues. |
| `next_share`, `share_grows_iff` | The exact test for when a household's share of ownership grows. |
| `vote_decides_share` | One economy of two dates. Votes by claims lower the small owner's share, votes by work raise it. |
| `rewrite_witness`, `levy_seen_witness` | Yearly numbers for the loop under a rewritten rule and for the vote between the two economies. |

**NEGATIVE.**

- `end_levy_NEGATIVE`: end the levy for good and no floor of capital serves every length.
- `no_claims_NEGATIVE`: a household without claims gains from ending the levy at every node, if it looks only at
  its own dues.
- `arrears_NEGATIVE`: dues that may be paid late do not protect the levy, even with a charge on top.
- `one_date_NEGATIVE`: with one date the levy falls even when voters see everything.
- `closed_agenda_NEGATIVE`: if nobody may propose the levy again, the economy stays without it for ever, although
  everybody would change that.
- `floor_NEGATIVE`: without a largest levy there is no floor of income.
- `shut_gate_NEGATIVE`: behind a shut gate a household cannot even keep its claims.
- `own_dues_NEGATIVE`: with no last date, voters who see only their own dues do not guard the limit.
- `conditions_clash`: the patience used there excludes the condition for owners who never work.
- `zero_on_menu_NEGATIVE`: with zero on the menu, zero wins the vote on size.
- `wages_alone_NEGATIVE`: earning more from work than one's share of claims does not make the share grow.

**Remaining gaps.**

- On finite trees the length from which the levy is worth more exists but is not computed, and the comparison is at
  the first date. With no last date it is at every node.
- One of the two economies compared always has no levy for good. A levy
  above the upper limit that also opens a gate is not covered by the guard on that limit.
- The menu of sizes holds only those that keep financing open after a quiet date.
- Nothing is claimed about shares in the long run.
- The vote between two economies repeats the values of whole trees with weights fixed at the first claims. It is not
  a vote inside one tree.
- When voters look only at their own dues, what happens to a motion in the middle of a long tree is open.
- The voting rule and the evidence standard are not up for a vote.
- Shocks to the running costs of the institution are left out, and every household has some labour.
