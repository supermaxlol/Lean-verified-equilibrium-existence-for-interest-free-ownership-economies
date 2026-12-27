# Loans in the core with no last date

Module: `CompleteLoopBorrowForever.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopBorrowLimit` puts a limit on loans into the core and leaves existence open. Here it is
proved for small limits. A loan is a loan of claims. Who owes `x` claims pays at the next date what
those claims bring, good or bad. No interest is fixed in advance. All claims less all debts add up to
capital.

**The theorem to cite is `small_limit_loop`.** It says that an equilibrium exists. It doesn't say
that there is only one.

## The order of the constants

1. First the data: technology, patience, labour, the bound `lbar` on the levy, and a bound `k` on how
   often financing is shut in a row. The set of shocks is not one of these data.
2. From these alone the band `m0 ≤ K ≤ M` for capital and the least capacity `cT`.
3. Then `ε > 0`, from the band. The floor for capital doesn't depend on the limits.
4. Then any finite set of shocks and its tree with no last date, any chances, any levies up to `lbar`, and any limits
   `s j n` with `0 ≤ s j n ≤ ε * (least labour of j)`. The same `ε` serves all of them.

## PROVED

- `small_limit_loop`: for each such economy there is a vote equilibrium with no last date in which
  nobody owes more than `s`. Capital stays in the band. No decisive coalition gains from another
  split of the levy or another investment at any node. Members of a coalition compare plans that may
  owe up to the limit too.
- `zero_is_core_inf`: with the limit zero, the equilibrium is `VInf.VoteEq`, the core's own.
- `loans_limit`, `slopesF_of_limit`: equilibria on trees cut at a last date
  (`CompleteLoopBorrowTree.loans_on_every_tree`) have a limit, and it is one with no last date.

## What is assumed about the limits

- `Lims.shut`: **while financing is shut, a limit wears down as capital does**, by the factor `1 - δ`
  at each shut node. This is a rule about loans, not a result. Without it the household's problem at a
  shut node is not the core's. When financing is always open it says nothing.
- `SmallF.small`: a limit is a small part of the household's labour. So who never works may not owe.
  See `CompleteLoopBorrowLimit.no_worker_on_loans_NEGATIVE` for why that is no accident.
- Limits may differ by household and by node. They are given and not voted on.

## Limits

- `ε` exists and is not computed. It depends on `k`.
- Who owes has no votes from claims. It votes with the weight zero, as in `CompleteLoopBorrowLimit`.
- Nothing is said about a debt that is not paid. Everybody can always pay here, since limits are small.
- Loans with a fixed interest are not in the model.
- For limits that are not small, existence is **OPEN**. `CompleteLoopBorrowSmall.large_limit_NEGATIVE`
  names the step that fails.
- That somebody uses a small limit is in `CompleteLoopBorrowSmall`.
