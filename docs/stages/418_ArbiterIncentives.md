# Stage 418: incentives of whoever decides disputed claims

Status: PROVED

File: [`formal/ArbiterIncentives.lean`](../../formal/ArbiterIncentives.lean). Status: **proved** (full compile: 0 errors, 0 warnings, 11 declarations with qualified `#print axioms` lines (9 previously audited, all `[propext, Classical.choice, Quot.sound]`; the 2 witness/NEGATIVE declarations below are single-file checked locally, pending CI)).

## Question
Stage 413 showed the pool's accounting stays sound whatever the arbiter decides. When does
the arbiter decide honestly?

## Model
The arbiter is paid a fee `f` per case. A side payment `b` is offered for a wrong ruling.
An audit happens with probability `q` and, if it finds a wrong ruling, takes the arbiter's
stake `S`. The arbiter is risk-neutral, and audits are assumed accurate.

## Results
- `flat_fee_corruptible`: if `q·S = 0`, any positive side payment makes a wrong ruling
  strictly better.
- `honest_iff`: honesty is weakly optimal iff `b ≤ q·S`.
- `contingent_fee_bias`: a fee paid only for one ruling acts as a side payment of size `f`.
  `flat_fee_neutral`: a flat fee has no such effect.
- `minAudit_deters`, `minAudit_least`: the least audit probability that deters side payments
  up to `B` is `B/S`.
- `stake_audit_tradeoff`: that probability falls as the stake rises.
- Example: `B = 10`, `S = 100` gives `q = 1/10`; a stake of 200 halves it.

## Not proved
- That audits detect wrong rulings.
- Collusion between the arbiter and the auditor.
- Risk-averse arbiters.
- That such stakes can be posted in practice.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `witness_minAudit_deters` applies `minAudit_deters` and `minAudit_least` at `B = 10`, `S = 100`: minimal audit probability `1/10` deters every bribe `b ≤ 10` and no smaller probability deters the maximal bribe.
* NEGATIVE: `minAudit_deters_NEGATIVE` drops `hb : b ≤ B` in the same model with bribe `20` at fee `0`: wrong ruling pays `20 - 10 = 10 > 0`, deterrence fails.
* Composition: Composition is within the stage (deterrence plus minimality at the same numbers); connection to stage 413's arbiter predicate is by interpretation, so formal cross-stage composition is OPEN.
* Hollow test: Deterrence and minimality are derived from the payoff comparison. Label unchanged: PROVED.
