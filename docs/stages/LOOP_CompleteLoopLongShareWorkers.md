# The share of a household that works, in the long run

Module: `CompleteLoopLongShareWorkers.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopLongShare` settles the long-run share of owners who never work. Here are
the households that work. The answer has two parts, for a certain future.

## PROVED

- `loses_ground`: while a less patient household carries claims, its consumption falls
  at every date as a part of a more patient one's, by `(β i / β j) ^ (1 / σ)` or more.
- `runs_out`, `less_patient_worker`: so a less patient household that works holds none of
  all claims at dates that never stop coming. It can always live on its pay, so it
  does not vanish as an owner who never works does. But its share has no floor above
  zero, however much it works.
- `any_division_lasts`: when all have the same patience, and it is worth the return on the
  first capital, the first division of claims lasts for ever in a vote equilibrium.
  Labour and curvature may differ. The ballot on the levy is a real one: those who
  hold less of the claims than of the labour would move the levy to claims, and they
  are not decisive.
- `CompleteLoopLongShare.scaled_ratio`: with real risk, closures and votes too, a household
  with `t` times the labour and `t` times the first claims of another of the same kind
  holds `t` times its claims at every node.
- `runs_out_witness`: two workers with the same labour and patience `0.96` and `0.94`, at
  yearly numbers.

## NEGATIVE

- `share_not_settled_NEGATIVE`: labour, patience, curvature and technology do not settle the
  long-run share of a household that works. In one yearly economy with two workers of
  one kind, every part from a half to all is the first one's part at every date, for
  some first claims.

## What this says

In a certain future a gap in patience takes the less patient household's claims away
again and again. With equal patience nothing in the economy pulls shares together:
at rest they stay where they started. Working does not change that.

## Limits

- `runs_out` and `less_patient_worker` need a certain future, open financing and the same
  curvature as the more patient household. Whether the share stays at zero from some
  date on is not claimed. For real risk and unlike curvature see `CompleteLoopRiskRunsOut`: it still comes
  back to holding none. How much it holds in between is **OPEN**.
- `less_patient_worker` is about vote equilibria whose capital and capacity stay in a band
  above zero. The existence theorem gives one.
- `any_division_lasts` is at the capital where the return is worth exactly the patience. It
  needs compute that is plentiful and does not wear out. Where shares go from another
  first capital is not computed.
- It gives one equilibrium. That there is no other is not claimed.
