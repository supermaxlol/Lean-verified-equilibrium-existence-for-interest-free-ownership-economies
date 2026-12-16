# Stage 432: welfare comparison of distribution rules

Status: PROVED

File: [`formal/GovernanceWelfare.lean`](../../formal/GovernanceWelfare.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 9 clean audits).

## Results
- `full_payout_pareto`: with strictly increasing utility, every rule that pays out the whole amount
  is Pareto efficient. Pareto efficiency does not rank the rules.
- `utilitarian_bound`, `rule_bound`, `equalizing_attains`: with concave utility, total welfare is at
  most `n · u((Σ b + T)/n)`. A rule that equalizes final resources attains this bound.
- `pro_rata_not_utilitarian`, `equal_violates_rights`: the two rules trade off.
  - With log utility, equal prior resources and shares (1, 0), pro rata gives final resources
    (3, 1). Equal split gives (2, 2), which has strictly higher total welfare.
  - Equal split pays the full owner 1 instead of its pro-rata claim of 2.
- `pro_rata_incentive`, `equal_no_incentive`: under pro rata, a household's payout rises with its
  stake. Under equal split, it does not depend on the stake.

## Not proved
- Which social welfare function to use. That is a normative choice.
- Welfare over many cycles when contributions respond endogenously.
