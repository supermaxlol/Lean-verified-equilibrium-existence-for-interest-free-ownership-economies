# The vote on who pays the levy, when the levy lowers hours

Module: `CompleteLoopHoursVote.lean`. Label: **PROVED** at given capital, capacity and coming prices. The existence of a
whole path with voted splits, for every economy, is **OPEN**. Author: Shehzad Ahmed.

Households vote on the part of the levy charged on capital income. The rest is on wages, and it lowers hours, output and rent.

| Result | Content |
| --- | --- |
| `two_income_unbeaten` | With two kinds of income, any compact menu has an unbeaten option for a quota of at least one half. No single peak is assumed. |
| `split_vote_unbeaten` | The vote on the split has an unbeaten outcome. It is the best split of the weighted median household, ordered by labour share against claim share. |
| `payS_path`, `vote_ranks_utility` | The payoff is the household's wealth on the path, and wealth ranks its utility. |
| `owner_best_split` | When capacity binds, a pure owner has one best split and may want to pay part of the levy. |
| `two_peaks` | An owner's payoff can have two peaks. The condition `hpay` of `ballot_limit` can fail here. |
| `vote_witness` | An equilibrium path with chosen hours on which each date's split, a quarter on capital income, is the one unbeaten split. |
| `low_quota_NEGATIVE` | Drop only "the quota is at least one half". With a quota of one third every split is beaten in the witness economy. |

## Limits

- **OPEN:** a whole path with voted splits for every economy. The median household can have two best splits and jump
  between them, so the votes branch's fixed point does not carry over as it stands.
- Voters take coming returns, wages and votes as given. No household votes with negative claims.
- The levy, its part by labour share and invested rent are given. Wealth does not change hours.
