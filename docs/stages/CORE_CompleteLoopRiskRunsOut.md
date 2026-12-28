# The less patient run out of claims with real risk

Module: `CompleteLoopRiskRunsOut.lean`. Label: **PROVED**, with the limits named below. Author: Shehzad Ahmed.

`CompleteLoopLongShareWorkers.runs_out` says that a less patient worker comes back to holding no claims. It needs a certain
future and one curvature. A worker with risky wages may save against the risk, so it was OPEN whether the
same holds then. It does. Saving against risk changes how long it takes and not whether it happens.

## PROVED

- `euler_eq`, `euler_ge`: saving at the margin, for any best plan at given returns and incomes. The equality asks for financing
  open at the node and its next nodes. The other asks for the node alone.
- `gap_step`: while `i` carries claims, at some next node its marginal utility over that of a more patient `j` is higher by
  `β j / β i` or more. Both weigh the same shocks and returns, so risk drops out.
- `gap_grows`, `runs_out_at`: so at some node `N` dates later it is higher by the power `N`. Floors and tops on what
  the two use stop this. Financing is open at every node of that stretch, on all branches.
- `runs_out_from`: from every node some history brings `i` to a node out of which it carries nothing. `j` may be an owner who
  never works. The number of dates may depend on the node.
- `runs_out_soon`: when both have a floor and a top, one number `N` of dates serves all nodes.
- `unlikely`: when every shock has a chance of at least `ε`, the chance to carry claims at all of the `q N`
  dates after a date is at most `(1 - ε^N)^q`. This is a finite sum over histories.
- `back_from`, `back_to_limit`: the same for any equilibrium with limits, on loans or as a lock.
- `holds_nothing_again`, `worker_comes_back`: in the core, with votes and levies.
- `grant_sold_again`: an equal grant that may be sold doesn't change this.
- `owes_all_again`, `small_loans_come_back`: with small loans it comes back to owing all it may. Such equilibria exist on every tree.
- `back_to_lock_risk`: with a locked part of the grant it comes back to exactly what is locked.
- `risk_runs_out_witness`, `lock_risk_witness`: yearly numbers, patience `0.96` and `0.94`, and a levy of 1% or 2% after
  each history.

## NEGATIVE

- `equal_patience_holds_NEGATIVE`: two households in proportion with the same patience carry claims at every node, whatever the
  risk. So the gap in patience cannot be dropped.

## What this says

A free market in claims takes a less patient worker's claims away again and again, with risk or without it. It may
earn them back in between. The bound on the chance goes to zero as `q` grows, so to hold claims for ever has no chance. That
last sentence is about all dates at once and is not a theorem here. What is proved is the bound for each finite stretch.

## Limits

- Financing is open at every node in the results on equilibria. `runs_out_soon` needs it only for `N` dates after the node, so it
  also speaks of economies with closures when such stretches come.
- It is not said how much of the time the less patient hold nothing, nor how much they hold in between.
- Equal patience is looked at only for households in proportion, claims to labour. Without the proportion it is not
  looked at here.
- In the two witnesses the only risk is a levy of 1% or 2% of output, which is a small risk to wages. The theorems cover any
  risk that leaves pay above a floor.
- `N` is not computed. It depends on the floors and tops, and the proof gives large numbers.
- The income of the less patient one stays above zero. Two owners who never work are in `CompleteLoopLongShareRisk`.
- The loans are small and their limits are given.
