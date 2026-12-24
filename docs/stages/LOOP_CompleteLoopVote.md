# Votes that set the levy split and compute investment

Modules: `CompleteLoopVoteShares`, `CompleteLoopVoteEconomy`, `CompleteLoopVoteBallot`,
`CompleteLoopVoteExistence`, `CompleteLoopVoteEffects`, `CompleteLoopVoteWitness`,
`CompleteLoopVoteChain`. Label: **PROVED** for log utility and full depreciation, with the limits on
voters named below. Author: Shehzad Ahmed.

In the complete core the ballot equalled ownership shares and decided nothing. Compute capacity was
fixed and the levy fell on wages by assumption. Here votes decide two things at every date: how the
upkeep levy is split between capital income and wages, and how much compute rent is invested in
capacity. The outcome of each vote is derived from each household's own lifetime wealth. No outcome
is supplied.

## The economy

- **Households** are those of `CompleteLoopSavingWorkers`: log utility, own patience, starting claims
  and labour share. Each saves out of claims plus human wealth.
- **Capacity** is a state: `C_{t+1} = (1 - d_c) C_t + I_t / b_c`. The compute market of each date
  clears on that date's capacity (`CompleteLoopRationed` at `atCap P C`).
- **Rent** is positive only when capacity binds. `I_t` is the voted share `θ_t` of the most useful
  investment: at most the rent, and never beyond next date's demand. The rest of the rent is paid out
  by claims.
- **Upkeep** is the institution's levy path. The share `τ_t` falls on capital income and the rest on
  wages. The two parts always add to the upkeep.
- **Voting rule**: any rule of Stage 1265 with continuous weights and a quota of at least one half.
  One claim one vote and one household one vote are both cases.

## Results

| Result | Content |
| --- | --- |
| `consistent` results in `CompleteLoopVoteEconomy` | On every consistent path claims start at `x0_j K0` and clear, budgets hold, wealth grows at patience times the return, plans are optimal at every horizon, claims are never negative, capacity follows its law, goods balance. |
| `split_vote_is_utility_vote` | A household ranks the splits by lifetime wealth, and that is the ranking by the utility of its best plan. |
| `invest_vote_is_utility_vote` | A household prefers another investment share to the one in force exactly when that share leaves it positive wealth and gives its best plan more utility. |
| `payT_sub`, `payI_le` | Who gains from each option. The levy moves to capital income in the interest of those whose labour share exceeds their claim share. |
| `vote_equilibrium_exists` | An infinite-horizon equilibrium exists in which, at every date, no split and no investment share beats the one in force. No capital range is assumed. |
| `split_bottom`, `split_top` | The split goes to the end of the menu that the decisive side prefers. |
| `owners_keep_scarce` | When households that live from claims alone decide, investment never brings capacity up to next date's demand. The rent stays positive. |
| `workers_build_full` | When households whose wage gain outweighs their rent loss decide, all useful investment is made. |
| `levy_moves_to_capital` | One working household, strictly the most patient: votes by claims move the levy to capital income in finite time and keep it there. In the issuance model of Stages 882 and 891 a share-weighted vote never changes its rule. Here it does. |
| `vote_chain_closes` | The whole milestone chain on the voted path. Each household owes its claim share of capital income's part of the levy and its labour share of the wage part; these are nonnegative, add to the upkeep, and appear in its budget. Governance now feeds back into household income and next date's capacity. |

## Witness: one economy, two ballots

`votes_change_economy`. Three households of patience `1/8`. One owns two thirds of the claims and
does not work. Two own one sixth each and do half of the work each. A cost surge at date 0 raises
upkeep from `1/16` to `1/8` of output. An equilibrium exists under each ballot, and the table holds
for every equilibrium.

| | Votes by claims | One household one vote |
| --- | --- | --- |
| Who pays upkeep, dates 0 and 1 | wages, all of it | capital income, all of it |
| Net wages at date 0 | 45/16 | 15/4 |
| Capital at date 1 | above 1.06 | below 0.86 |
| Compute at date 1 | below demand, rent positive | equal to demand, rent zero |
| Output at date 1 | above 15 | below 14.5 |
| Owner's claim share at date 1 (2/3 at date 0) | below 2/3 | above 2/3 |

This is a comparison in one economy. It says nothing about which ballot is better in general.
`vote_chain_witness` gives the whole chain on an equilibrium of the same economy, and
`levy_moves_witness` an economy whose vote changes along the path.

## NEGATIVEs

- `slack_NEGATIVE`: capacity 64 against a demand of 1. The rent at date 0 is zero, every household is
  indifferent between all investment shares, nothing is invested whatever was voted, and capacity
  falls to `304/5`.
- `unpayable_split_NEGATIVE`: drop `share_hi` and keep every other condition (upkeep `3/10` of
  output, wages `1/4`). The owner's vote decides and strictly prefers the whole levy on wages to every
  other split, but net wages there are negative. Its last part, that an idle institution leaves its
  viable set, is a separate fact from Stage 1862. Nothing links it to the unpaid levy on the path.

## Reused

`CompleteLoopSavingWorkers` (wealth shares, ratio recursion, `log_plan_optimal`), read off at a
surrogate economy rather than derived again; `CompleteLoopRationed` and `CompleteLoopJoins`
(market clearing, rent); Stage 1265 `VotingRule` and Stage 1081 `Decisive`;
`FixedPointToolkit.brouwer_interface`; Stage 1862; `CompleteLoopChain`. Stage 494's `condorcet` and
Stage 548's `payout_vote` give an unbeaten option on one date for given payoffs. They are not used:
here payoffs depend on the path that the votes shape, so the votes are solved with the path.

## Assumptions (`VHyp`) and gaps

- Log utility and full depreciation, as in `CompleteLoopSavingWorkers`.
- **Voters take the coming returns, wages and votes as given.** On investment they look **one date
  ahead**: added capacity counts through the next date's income only. Voting that foresees its effect
  on later prices and votes is OPEN.
- The two questions are voted on **one at a time**. A vote on both at once is OPEN.
- Labour sits with the most patient households, and they start with enough claims
  (`start_claims`), so no household borrows and vote weights are never negative.
- The menu of splits holds only splits that both sides can pay. `share_lo` and
  `share_hi` give this; `VHyp.wage_ok` proves the wage side from them. An
  institution that fails and stops recognising claims after an unpaid levy is not modelled on the
  path. The NEGATIVE shows the case outside the menu.
- Uniqueness is not claimed.
- Capacity loss, build cost and the upkeep path are inputs.
