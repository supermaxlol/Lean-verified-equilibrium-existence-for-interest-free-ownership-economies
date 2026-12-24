# Repair that can fail: the institution under real uncertainty

Module: `CompleteLoopRepairRisk.lean`. Label: **PROVED** on the institution's side, with households
that plan as if financing stays open (named gap below). Author: Shehzad Ahmed.

Until now the core was given its disturbance path, and repair always worked. Here the shocks are
drawn, the levy is set before each draw, and a levy that is too small makes the repair fail.

**Random.** The shocks, from a finite set, with chances that may depend on the whole history. Each
shock is read as one of the eight disturbances of Stage 1862.

**Chosen before the draw.** The levy. It sees the history and the state, never the next shock.

**Derived.** The realised cost, `repairCost`: twice the administrative cost after the disturbance,
less the budget left. It pays this date and keeps the next date's administration in reserve.
Whether the repair works, viability and open financing all follow from the cost and the levy.

**Given.** The chances, the starting costs and how disturbances change them, the levy rule until
votes set it, and what an unfunded repair does: the money is spent, nothing is restored, and the
facility the financing gate needs is not staffed.

A failure closes financing until a later levy covers the cost again.

| Result | Content |
| --- | --- |
| `repair_iff` | The next state is viable, and financing is open, exactly when the levy covers the realised cost. Holds from states that failed earlier too. Closure comes from Stage 1834's critical gate. |
| `state_law` | The chance of any property of the state at a date, on OWRV's trajectory measure. |
| `survival_chance`, `survival_forever` | The chance of no failure up to date `n` is the recursion `surv`. Survival forever is its limit. |
| `open_chance` | The chance that financing is open at a date, earlier failures and later repairs included. |
| `certain_iff` | Survival forever has probability one exactly when, at every reachable history, the levy covers the largest cost with positive chance. |
| `surv_le`, `surv_ge`, `fails_eventually` | Failure chance at least (at most) `p` at each date gives survival at most (at least) `(1 - p)^n`. With `p > 0` failure is certain in the long run. |
| `surv_mono_levy` | A higher levy plan never lowers the chance of survival. |
| `maintenance_eq_instPath`, `riskChain_maintenance` | The old always-repaired model is the special case where the levy always covers the cost. The state is exactly `instPath`. |
| `cap_closed`, `cap_unbroken`, `cap_first_failure` | While financing is closed no new claims are issued and capital only wears out. Capital follows the equilibrium path until the first failure, which takes it off that path. |
| `reach_weights`, `nodeProb_weights`, `histProb_traj`, `nodeOpen_child`, `nodeKappa_child`, `closed_claims`, `closed_total` | The same objects on the households' tree. The nodes are the histories the law can produce (`reachTree`), so the possible shocks may change with the history. Node chances add up over the next shock. A node is open exactly when the levy set at its parent covers the cost of its last shock. At a closed node a household carries out at most the undepreciated part of the claims it brought in. Both plug into `TreeEcon`, as `ProbWeights` and the switch `κ`. |
| `risk_chain` | From conditions on technology, patience and the levy alone (`Plain`), with no assumed capital range. With a levy plan fixed by date, one equilibrium capital path serves every shock path. The economy's links hold on it at every date, with each household owing its labour share of the levy out of its wages. The whole milestone chain holds up to date `n` with exactly the survival chance. |
| `below_mean_can_fail` | A levy below the expected cost fails with positive chance (Stage 1192). |
| `risk_witness` | An economy with yearly numbers, a law that depends on the history and cuts the budget with chance `1/4`, and a levy of 150, or 1.5% of output. The chain survives to date `n` with chance `(3/4)^n` and fails in the long run with probability one. |
| `certain_witness` | The same economy and shocks with a levy of 200, or 2% of output. The whole chain holds forever with probability one. At any capital households are left with half a percent of output less. |
| `reopen_witness` | A cut under the levy 150 closes financing. The same levy reopens it at the next quiet date. |
| `reach_witness` | The law that cuts the budget gives `ProbWeights` on the tree of its own histories at any length. On the tree of all histories it does not, since a cost surge has chance zero. |
| `tree_witness` | A tree with two shocks and the levy 150. The law gives `ProbWeights`, the node after a cut is closed, and its limit binds: half a unit can leave it, a full unit can leave the open node. |
| `full_depreciation_NEGATIVE` | With full depreciation a closed node carries nothing out. |
| `mean_levy_NEGATIVE` | A levy equal to the expected cost, rounded up, survives with chance only `(1/2)^n`. |
| `recurring_cost_NEGATIVE` | If budget cuts keep a chance of at least `p > 0`, any levy that stays below twice the starting administrative cost fails at some date with probability one. |

## Remaining gaps

- Households do not see the risk in this file. The path in `risk_chain` is an equilibrium only on histories
  without a failure. `CompleteLoopRepairTree` puts the institution on the households' event tree, where
  they do see it.
- The limit at a closed node is a rule for each household. The institution only blocks new claims, so
  trade in existing claims is left out here. The limit needs depreciation below one: with full
  depreciation a closed node carries nothing out, and its children have no capital and no income.
- Debt in the yearly witnesses. Both households work half the time and one is less patient. Nothing
  here says that claims stay nonnegative, and a check on paper says that the less patient household
  ends in debt. The tree economy rules debt out in each household's own choice.
- Compute's rent goes to nobody in `risk_chain`. The single chain counts compute's whole price as
  goods used up, so goods are lost when capacity is short. `CompleteLoopTreeEconomy.goods_core` pays
  the rent to the owners.
- The levy rule is given until votes set it.
- In `risk_chain` the levy plan depends on the date only. A levy that reacts to past shocks moves net
  wages, so it needs the event tree too.
- The limits of `CompleteLoopCapitalRange` carry over: the range is proved to exist and not computed,
  and curvature one and zero depreciation are left out.

Builds on: Stages 1192, 1834, 1861 and 1862, `EndogenousLoopClosure`, `CompleteLoopDisturbanceLaw`,
`CompleteLoopOneChain`, `CompleteLoopCapitalRange`, `CompleteLoopTree`, and OWRV's `InfiniteSurvival`.

Two gaps that hold here too:

- The whole levy is booked as used up. `CompleteLoopRepairLedger` splits it by use, and gives the rule
  under which nothing piles up.
- Compute capacity is free. It is the same at every node, costs nothing and never wears out.
