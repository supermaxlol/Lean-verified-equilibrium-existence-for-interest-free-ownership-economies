# The complete loop with log utility, or any curvature of one and above

Module: `CoreAnyCurvature.lean`. Label: **PROVED**, with one **NEGATIVE**, with the limits named below. Author: Shehzad Ahmed.

`complete_no_last_date` asks that everybody's curvature is above one. That leaves out log, which many would try first.
Here log is allowed, for everybody or for some.

## PROVED

- `loop_any_curvature`: the complete loop with no last date when each household has its own curvature, one or more. Votes, real shocks,
  failed repairs, compute that wears out, the institution's budget and the balance of goods are all as in `complete_no_last_date`.
- `loop_log`: the same with log utility for everybody. Nothing is asked of somebody who never works.
- `any_curvature_in_band`: one band for capital and one floor under compute serve every tree, levy and pattern of closures, for any curvatures of one and above.
- `bands_sig`: one band serves all curvatures above one and up to a given one at the same time.
- `voteEqA_iff`: where nobody's curvature is one, the outcome here is the core's own `VInf.VoteEq`.

## NEGATIVE

- `linear_NEGATIVE`: curvature zero can't be added. Where financing is open and a unit saved is worth more than a unit eaten, `β E[r] > 1`, somebody
  with curvature zero always wants to save more. So there is no outcome in which everybody eats.

## Witnesses

- `any_curvature_witness`: the yearly town with chosen hours, votes by claims and a budget cut with chance `1/4` at every date, for every pair of
  curvatures of one and above. Log for both is one case, and log beside curvature 2 is another.
- `owner_log_witness`: the same shocks where the owner holds all claims and never works. The owner's curvature may be anything from one to `3/2`.

## One utility

`uAny σ c` is `log c` when `σ = 1`, and the core's `crraUtility σ c` otherwise. `VoteEqA` is the core's `VInf.VoteEq` word for word with that utility.

## How

1. Take vote equilibria at curvatures just above one. Prices, pay and the law of capital don't see curvature, so only the plans and the votes change.
2. `bands_sig`: one band for all of them. Curvature enters the least wealth people want only through `(β R)^(1/σ)`. With capital low enough `β R` is at least one,
   and then a lower curvature only makes people want less. The band is found for the highest curvature. No core file is changed.
3. `CoreLateMeals.best_limit`: a part of the best plans converges to a best plan at the limit curvature. Plans are not compared directly. A small move towards any rival gains
   nothing, at finitely many nodes, up to the worth of late meals, and that worth is bounded for all curvatures at once.
4. `curvature_closed`: a ballot's slopes use only `c ^ (-σ)`, which goes to `1 / c`. So whoever wants a change at the limit wants it just before.

## Conditions on patience and wear, one line each

- `β < 1` for everybody **stays**. It bounds the worth of late meals.
- `0 < δ < 1` **stays**. It keeps the band, as in the core.
- `β (1 - δ) ^ (1 - σ) < 1` for somebody who never works **falls away at log**, where it reads `β < 1`. Above curvature one it stays, and `patient_owner_NEGATIVE` says why.
- Nothing is asked of the patience of anybody who works, as before.

## Limits

- **Curvature below one is OPEN.** It needs a change in the core's own list of conditions.
- In `linear_NEGATIVE` it is a given that `β E[r] > 1` at the node. No economy is worked out in which it holds.
- The versions with loans, the claims market, fixed-interest loans, the voted levy on chosen hours and the locked grant each have an existence proof of their own. Log is not added to them here.
- One outcome, stability and long-run shares are not extended to log here.
- The limit gives an outcome. It doesn't say that every outcome with log is such a limit.
- Somebody without work must have no pay at any node (`any_curvature_in_band`). In `loop_any_curvature` that holds by itself.
- Everybody keeps the same tastes at every date.
