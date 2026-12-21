# Stage 432: welfare comparison of distribution rules

Status: PROVED

File: [`formal/GovernanceWelfare.lean`](../../formal/GovernanceWelfare.lean). Status: **proved** (9 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 11 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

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

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_proRata_sum` applies `proRata_sum` and `equalRule_sum` at two households, payout `10`, shares `![1/4,3/4]`: both rules pay out exactly `10`.
* NEGATIVE: `proRata_sum_NEGATIVE` drops `hx` (shares sum to one) in the same model: shares `![1,1]` pay out `20`, not `10`.
* Hollow test: the witness conclusion is exact total payout under both rules, and the NEGATIVE is a different total payout; neither restates the share hypothesis.
* Composition: OPEN. The witness does not compose the payout identities with `full_payout_pareto` or `utilitarian_bound` into a welfare ranking statement for this model; no social welfare function is chosen. Label unchanged: PROVED.
