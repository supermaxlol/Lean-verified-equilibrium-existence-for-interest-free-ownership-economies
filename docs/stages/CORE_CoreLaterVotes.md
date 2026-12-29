# Two vote dates on the voting rule: why "change now and undo later" fails

Module: `formal/CoreLaterVotes.lean`. Label: **PROVED**. Author: Shehzad Ahmed.

`CoreForesight` evaluates one vote on the voting charter at date `0` while voters foresee every future levy vote. This module asks whether a majority can gain by changing the charter at date `0` when people also foresee a **second vote on the charter itself** at any later date `T`.

## Main results

- `above_stays_withRules`: class ordering between claim shares and labour shares (`CoreAboveStays.above_stays`) holds across arbitrary shock trees, bounded closures, and **any** history-dependent schedule of voting rules `rl : IHist S → VotingRule I`, proved by transporting equilibrium allocations to a non-decisive auxiliary charter (`quietRule`).
- `twoRules_exists`: for every switch date `T` and every valid pair of charters `(r0, r1)` (`r0` before `T`, `r1` from `T` onward), an infinite-horizon stochastic vote equilibrium exists.
- `no_undo_claims_at_T` and `no_undo_heads_at_T`: if votes by claims (`majorityRule`) are adopted at date `0`, the rich working class `G` puts the levy on work before `T` and still holds strictly more than half of all claims at every node of date `T`, so the head-majority `univ \ G` lacks decisive weight under `majorityRule` to vote the charter back at date `T`. Symmetrically, adopting `headsRule` at date `0` leaves `G` non-decisive at date `T`.
- `two_votes_keep_heads_rule` and `two_votes_keep_claims_rule`: at yearly numbers, for every second vote date `T` and any levy `0 < lam ≤ 1 / 500`, keeping the initial charter defeats switching at date `T` under continuation foresight (`LifeLossFrom T`), while switching at date `0` forfeits decisive power to undo the change at date `T` and inflicts `LifeLoss` from date `0` if kept.
- `promise_overturned_at_T_NEGATIVE`: at a 1% yearly levy (`CoreLockCost`), all three households consume strictly more at rest when the levy is on work (`τ = 0`) than when it is on claims (`τ = 1`), yet in every equilibrium where `headsRule` governs from date `T` onward, voters overturn `τ = 0` and return the levy to claims at every date `t ≥ T`.

## Prior literature and scope boundaries

Self-stable constitutions in abstract social choice go back to Barbera and Jackson (2004), and long-run capital-tax incidence goes back to Judd (1985) and Chamley (1986). Here constitutional persistence across two vote dates is determined inside a dynamic productive-ownership equilibrium by endogenous claim accumulation.

Off-rest continuation utility comparisons from arbitrary `K_T ≠ K` at date `T`, self-expiring statutory charter trials written into law at date `0`, and unlimited charter re-votes across more than two dates remain open.
