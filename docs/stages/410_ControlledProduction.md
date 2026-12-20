# Stage 410: control with economic effect

Status: PROVED

File: [`formal/ControlledProduction.lean`](../../formal/ControlledProduction.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 declarations with qualified `#print axioms` lines (9 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Model
Owners vote on each enterprise's capacity from the stage-407 menu. Household `i` values capacity `k` at `s i · profit k + b i k`. Here `s i` is its ownership share and `b i k` is a supplied private benefit of control. A voting rule gives weights `w`. The chosen capacity maximises `∑ w i (s i · profit k + b i k)`. Share, capped and equal voting (stage 406) are instances, and so is any other function of the shares.

## Results
- `chosen_exists`: a chosen capacity exists for every rule and benefit profile.
- `unanimity`: if there are no private benefits and `∑ w i s i > 0`, then the chosen capacities are exactly the profit-maximising ones. `share_rule_pos` and `equal_rule_pos` show that share and equal voting meet the condition whenever shares sum to one.
- `share_voting_chooses_one`, `equal_voting_chooses_zero`, `minority_loses`: in the counterexample the owners hold 90% and 10%, and capacity 1 loses 1 at price 1. The majority owner gets a private benefit of 19/20 from capacity 1.
  - Share voting chooses capacity 1, and only capacity 1.
  - Equal voting chooses shutdown.
  - The 10% owner's payoff is −1/10 instead of 0.
- `governed_cycle`: at every date each capacity is chosen by the rule applied to that date's ownership shares. An ownership-market equilibrium exists, holdings carry forward, and next resources are income plus the produced distribution. Ownership feeds back into production, and production into the next date's wealth and ownership.
- `governed_cycle_unanimous`: with no private benefits, any rule meeting the condition reproduces the profit-maximising cycle of stage 407.

## Limits
Not modelled: strategic voting, coalitions, observability of private benefits, and welfare ranking of rules beyond the counterexample.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_governed_cycle_unanimous` applies `governed_cycle_unanimous` to the two-household model, menu `{0, 1}` with capacity `1` costing `1/2`, price `1`, yield `2`, share voting `W s = s` (unanimity condition via `share_rule_pos`), no private benefits.
* NEGATIVE: `governed_cycle_unanimous_NEGATIVE` drops `hy` in the same model with yield `-100`: capacity `1` is the unique optimum, per-unit distribution `-50`, date-1 resources sum to `-98`, so the conclusion fails for any data.
* Composition: The headline composes the governed choice (`unanimity`) with the stage-400 cycle; the witness instantiates share voting specifically.
* Hollow test: Chosen capacity being profit-optimal and the cycle path are derived; menu, price, yield and voting rule are supplied. Label unchanged: PROVED.
