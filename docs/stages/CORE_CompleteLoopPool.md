# Households share the risk of their wages

Module: `CompleteLoopPool.lean`. Label: **PROVED and NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

In `CoreByPlace` each household's part of all wages may differ by shock: one is lucky, another is not. Here households share that
risk in a pool. At every date each puts in the part `θ` of what it earns, and gets back `θ` times its normal part of all wages. Nothing
is lent and there is no interest. The pool holds no reserve: what goes in at a date goes out at that date.

## PROVED

- `pool_loop`: the complete loop with no last date runs with the pool, and everybody foresees it. At every node each household's income is
  what it earns, less what it puts in, and what it gets. The payments of the pool add up to zero.
- `full_pool`: when everything is pooled each household has a fixed part of all wages, whatever happens.
- `fair`: if a household's part is the normal one on average, then so is what it gets from the pool.
- `pool_helps`: at one date, with one wage bill, such a household that eats its wages is no worse off on average, under every
  concave utility. That is about one date and a given wage bill, not about the worth of the endless future.
- `pool_stands`: people vote on `θ` once, before the first date, from a finite list of `p` parts. With a quota of at least `1 - 1 / p`, some part is
  beaten by no other when each household counts its whole endless future under each part, with the prices that part brings. For no pool against
  one pool, one half is enough.
- `pool_witness`: yearly numbers and real shocks. The first shock decides which of two households earns more from then on, and half of that is pooled.

## NEGATIVE

- `shared_shock_NEGATIVE`: a shock that hits everybody can't be pooled away. If all wages together are lower at one node than at another, then under
  every way to share them somebody earns less there.
- `never_unlucky_NEGATIVE`: a household whose part is above the normal one at some node pays more than it gets there. If that is so at every
  node, it only pays. It has no reason to join.

## Limits

- Once the vote is taken everybody is in. Whether each household would join by its own choice, and stay in when it is lucky, is OPEN.
- Luck here moves parts of one wage bill, so one household's good luck is another's bad luck. A person who loses a job while nobody else gains is not here.
- A household's part can't rise straight after a date with financing shut, so luck in the witness is drawn once, at the first shock.
- Hours are fixed, so nobody works less because of the pool.
- What each household earns has to be known. Who reads it, and whether the reading can be bought, is not here.
- Owners need no pool of this kind for damage: every claim is on all of the capital, so a loss falls on all claims in proportion (`CoreHits.owners_bear`).
- The limits of `CoreByPlace` on data by node hold.
- Earlier files study pools beside the core: `PoolVote.pool_vote` (Stage 494) votes on the rate when incomes are given, `HonestPool` bounds the rate when
  income can be hidden, and `VoluntaryComputeRiskPool.idiosyncratic_vs_aggregate` is the case of given incomes for `shared_shock_NEGATIVE`. What
  is new here is the pool inside the loop, where wages, prices and saving answer to it.
