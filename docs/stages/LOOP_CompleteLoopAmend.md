# Rules that people can challenge and change

Modules: `CompleteLoopAmend.lean`, `CompleteLoopAmendMotion.lean`, `CompleteLoopAmendValue.lean`,
`CompleteLoopAmendFloor.lean`. Label: **PROVED**, with the gaps named below. Author: Shehzad Ahmed.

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

**Remaining gaps.**

- The tree is finite. The length from which the levy is worth more exists but is not computed.
- The comparison of whole economies is at the first date only, and one of the two rules is no levy at all.
- The vote between two economies repeats the values of whole trees with weights fixed at the first claims. It is not
  a vote inside one tree.
- When voters look only at their own dues, what happens to a motion in the middle of a long tree is open.
- The voting rule, the evidence standard and the two limits themselves are not up for a vote.
- Shocks to the running costs of the institution are left out, and every household has some labour.
