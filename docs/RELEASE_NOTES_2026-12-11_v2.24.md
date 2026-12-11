# Release notes — 11 December 2026 (v2.24)

Extends v2.23 (725 modules, 5,038 audited declarations) with Stages 883–906 (24 modules, 174 audited
declarations). No earlier module is changed.

- Modules: 749 (was 725). Audited declarations: 5,212 (was 5,038).
- The new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## What is new

| Area | What is proved | Stages |
|---|---|---|
| Votes that look ahead | Forward-looking voters judge whole plans of rules and still pick constant plans: below the equal share the constant lowest rule is best at every date, at or above it pure pro rata is best (`forward_below_best`, `forward_above_best`, `forward_prefers_lower_iff`); today’s vote cannot steer later votes, strategically or share-weighted (`rule_frozen`, `today_prefers_one_iff`, `share_rule_frozen`) | 883, 890, 891 |
| A price in issuance | The sold part clears at a unique price (`price_clears`, `price_unique`); transfers sum to zero and a fair sale at `λ = 1` transfers nothing (`transfer_sum_zero`, `fair_sale_neutral`); price-taking bidders buy a positive finite amount only at the no-arbitrage price `p*`, where holders’ loss equals the grant’s value (`optimal_interior_price`, `dilution_equals_grant`) | 884, 887 |
| The joint path solved (unconstrained saving step; see v2.25 for the no-borrowing version) | Saving and issuance on one path, with grants counted as wealth (`grant_total_wealth`, `grant_rule_optimal`); with two households exactly one resting share exists and every path reaches it (`fixed_unique`, `path_converges_unique`), at a bounded geometric rate (`path_rate`, `path_geometric`); with equal patience and any number of households the only resting distribution is equal shares, reached geometrically (`stationary_unique`, `jointPath_converges`) | 885, 888, 892, 893 |
| Finite horizons | Horizon plans at stationary prices converge to the long-run plans (886), with the gap exact and geometric in the dates remaining (889), and both gaps tend to zero (902) | 886, 889, 902 |
| Cash shortfalls and credit | A cash shortfall is an exact zero-sum transfer (895), split by cash shares (896) and linear in total cash with an exact ceiling (899); the exact interest-free credit line `B* = max 0 (λγp* − C)` restores `p*` and any smaller credit leaves the price below `p*` (900); limited cash prices the sale at `min(p*, C/(λγ))` (894) | 894–896, 899, 900 |
| Rank and changing rules | Weak and strict rank order by patience and wealth is preserved at every date (897, 901), also when the rule changes every date (906); rules kept below some `λ̄ < 1` converge to equal shares under equal patience, with or without saving (898, 905) | 897, 898, 901, 905, 906 |
| The grant is the difference | With no grant (`λ = 1`) a less patient household’s share tends to zero at least as fast as `(β_i/β_j)^t` (903); with any equal grant (`λ < 1`, `γ > 0`) every share stays above the fixed floor `(1−λ)γ/n/(1+γ)` from date 1 on, whatever the patience weights (904) | 903, 904 |

So the joint saving-and-issuance path left open by Stage 882 is solved in the cases stated, and the
equal grant is exactly what stops the concentration that pure pro-rata compounding produces.

## Not claimed

- Uniqueness of the resting distribution, or convergence to it, with unequal patience and three or
  more households; convergence under a changing rule with unequal patience.
- A finite-horizon clearing price sequence and its limit; horizon results are at the stationary
  prices of Stage 878.
- Strategic voting coalitions or share transfers outside issuance; bidders with market power or
  strategic bidding; interest-bearing credit, or who supplies credit and at what risk.
- That patience differences are fair or unfair; the model shows the mechanics.
