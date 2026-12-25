# An honest reader, from what readers can lose

Module: `CompleteLoopHonestReader.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopWitness` needs one near reader at every node, and assumes it. Here
nobody is assumed honest. One hand can pay any reader for a wrong reading. A
reader has something to lose.

## The rule

- Every household is a reader. A share `τ` of the claims it carries out is at
  stake.
- A payment on wrong readings shows as claims without capital behind them
  (`CompleteLoopWitness.loss_on_claims`). Whoever counts the capital finds it.
  The count comes with chance `q`, and then the reader loses the stake.
- The hand can take at most a share `g` of the capital carried out at one date,
  so it has no more than that to pay readers with.
- A reader answers best (`Answers`): it reads wrong only when the payment covers
  the stake it can expect to lose.

## Results

- PROVED `someone_near`: when the hand has less than all the stakes together,
  weighted by the chance of a count, some reader is near. It is the sum of the
  stakes that counts, and not any one of them.
- PROVED `bought_iff`: the threshold is exact. All readers can be made to prefer
  one wrong reading exactly when the hand has more than that sum.
- PROVED `near_at_every_node`: in the core with no last date the condition is
  `g < q * τ`. It has three numbers in it, and no price, no output and no
  distribution of claims. It holds in every vote equilibrium in the band.
- PROVED `honest_no_last_date`: the Witness with no reader assumed honest. There is a vote
  equilibrium with no last date in which every reader reads true, no pause
  comes, the loop holds at every node, and at no node can the hand buy a wrong
  reading that agrees.
- PROVED `recount_near`: a recounter with a bond above `g / q` times the capital
  carried out gives a near recount.
- PROVED `honest_witness`: the yearly economy, with a tenth of the claims at stake, a
  count at every date and a limit of a twentieth.

## NEGATIVE

- `one_hand_NEGATIVE`: when `q * τ < g` one hand pays every reader, all of
  them prefer the same wrong reading, no pause comes, and more is confirmed than
  was produced. This is `agree_wrong_NEGATIVE` as a choice of the readers.
- `no_limit_NEGATIVE`: with no limit on what can be taken at one date (`g = 1`)
  no share at stake is enough, not even all claims with a sure count. The two
  sides are then at best equal. So the limit is needed.
- `flat_pay_NEGATIVE`: with nothing at stake any payment buys the reading.

## Limits

- The hand pays one reader at a time and the readers do not share what it takes.
- A lost stake is counted at its value when it was put up. The loss comes at the
  next date.
- The limit `g`, the share `τ` and the chance `q` are given. Nobody votes on them
  here.
- Readings that some readers sell while others read true cost a recount. That
  such a pattern and the equilibrium fit each other is not shown. What is shown is
  the equilibrium in which nobody sells, and that in every equilibrium the hand
  cannot buy all.
- A lost stake does not appear in the accounts, because nobody loses one in
  this equilibrium.
