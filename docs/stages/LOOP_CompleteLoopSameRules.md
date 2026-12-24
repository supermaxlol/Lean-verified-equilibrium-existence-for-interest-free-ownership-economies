# Same rules for everyone, with no last date

Module: `CompleteLoopSameRules.lean`. Label: **PROVED**, with a NEGATIVE. Author: Shehzad Ahmed.

| Result | Content |
| --- | --- |
| `rules_bind_all` | In every complete equilibrium there are numbers `r w qk ql`, chosen before any household is named, such that every household at every node keeps no debt, carries out at most the undepreciated claims it brought in where financing is shut, consumes `r n * ain + D.ℓ j * w n - a j n` and owes `qk n * ain + ql n * D.ℓ j`. |
| `majorityRule_anon` | The majority rule is anonymous: permuting shareholdings permutes weights the same way. |
| `rename` | If the voting rule is anonymous, permuting households with all their data sends a complete equilibrium with no last date to a complete equilibrium of the permuted economy, same plan, rule unchanged. |
| `same_rules_witness` | The same on `risk_witness`: swapping the two households is still a complete equilibrium under the same majority rule. |
| `named_rule_NEGATIVE` | A rule counting one named household's share double is not anonymous, and at equal shareholdings the named household alone is decisive while the other alone is not. |

Built on `CompleteLoopVoteTreeJoin.complete_no_last_date` and `risk_witness`, the chain and settlement of `CompleteLoopVoteNode` and `CompleteLoopVoteTight`, and `VotingPower.Decisive`.

Limits. The numbers are the same for everyone; outcomes are not. Renaming needs an anonymous voting rule and all household data permuted together. Nothing here says the levy rule or voting rule is itself chosen fairly.
