# Stage 1645 — RetainedEarningsDistributionJoint

# Retained earnings and distribution, jointly (Stage 1645)

Roadmap Joint Endogenous Equilibrium 1617--1666, Stage 1645:
`RetainedEarningsDistributionJoint`. stage integrated in v2.33; integrated in v2.33
into the formal library and integrated in v2.33. Classified BRIDGE by the
overlap audit: the retention/distribution choice already exists
(Stage 1212), and the exact surplus split already exists
(Stage 1251). This file redefines no retention policy, payout rule,
budget or funding predicate. It identifies, in one headline, the
optimal retention policy, the distribution it pays, the retained
cash left after reserve top-up, the one-for-one crowding of funded
investment by extra distribution, and the ownership incidence of
replacing retention by subscription. Draft 1573 is a name only in
the audit and is not cited as a proved leg.

**Headline.** `retained_distribution_joint` composes, inside its
proof, `OptimalComputeRetentionPayout.optimal_retention_exists` and
`OptimalComputeRetentionPayout.payout_crowds_investment`
(Stage 1212) with
`FundingPortfolioAndGoodsClosure.retained_distribution_split`
(Stage 1251), instantiated at the required distribution
`Dreq = SustainablePayout.pay κ I (best κ I T)`. That instantiation
is the bridge: the distribution in the surplus split is not a
second, supplied number, it is the steady payout of the optimal
retention policy, because `payoutShare pol = best κ I T`. The
portfolio leg carried from Stage 1212 is the ownership-value
consistency condition: an interior portfolio split exists exactly
at return equalisation between the goods return and the compute
return. The budget pair `(b, b')` in the crowding leg is not
identified with the fund `(κ, I, T)` or with the surplus split;
the base contains no common state joining them, and none is
supplied or claimed here. Joining them at one tuple is Stage 1646.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Claims share `κ`, inflow `I`, reserve target `T`, with `T * κ ≤ I` | Supplied; `T` is the members' required coverage, not derived here |
| Operating surplus, reserve top-up, minimum retained cash `retMin`, and the bounds placing the optimal payout inside the surplus | Supplied hypotheses; surplus generation from dated budget lines is Stage 1252, not reproved |
| Budgets `b`, `b'`, date `t`, saving, goods investment, funded compute cash `c`, `c'`, extra distribution `Δ`, and the line-by-line budget equalities | Supplied (Stage 1212 hypotheses) |
| Optimal retention policy `pol`, `payoutShare pol = best κ I T`, target met, least retention and largest payout among target-meeting policies, uniqueness, and target missed below `pol.r` | Derived (Stage 1212 `optimal_retention_exists`) |
| Distribution `D = pay κ I (payoutShare pol)`, retained cash with `retMin ≤ retained`, `0 ≤ retained`, and `D + retained + topUp = surplus` | Derived (Stage 1251 `retained_distribution_split` at the optimal payout) |
| Extra distribution `Δ` lowers retained cash and funded compute investment by exactly `Δ` | Derived (Stage 1212 `payout_crowds_investment`) |
| Subscription replacing retention raises subscribed funds one-for-one; post shares sum to one; a non-subscribing owner ends with post share zero | Derived (Stage 1212 `payout_crowds_investment`) |
| Interior portfolio split exists iff goods and compute returns are equal | Derived (portfolio leg of Stage 1212 `optimal_retention_exists`) |
| Identification of `(κ, I, T)`, the surplus split and `(b, b')` at one equilibrium tuple; derivation of `T`, `I` or the surplus; common fixed point | Not claimed; Stage 1646 and Gate C |

**NEGATIVE.** `distribution_above_surplus_no_split_NEGATIVE`: if
the required distribution plus reserve top-up plus minimum retained
cash exceeds the surplus, no distribution/retained pair splits the
surplus at all, by the necessity direction of Stage 1251. Retention
choice cannot manufacture the missing cash.

**Non-vacuity.** `witness_concrete` inhabits the retention and
split legs at stated numbers: claims share `1 / 2`, inflow `3 / 2`,
target `2`, optimal payout share and retention rate both `1 / 2`,
distribution `1`, retained `3 / 2`, top-up `1 / 2`, surplus `3`.
The budget-pair crowding hypotheses remain supplied data and are
not witnessed here.

**Status: PARTIAL (BRIDGE).** The joint reading is proved as
stated from the three named base theorems. This is not a new
retention optimum, not a derivation of the target, inflow or
surplus, and not the firm/issuance/ownership fixed point.


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.
