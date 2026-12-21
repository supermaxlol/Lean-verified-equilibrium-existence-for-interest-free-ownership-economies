# Loop theorem: one theorem for the whole loop

Module: `EndogenousLoopClosure.lean` (`formal/`). Label: **PARTIAL**.
Branch only; no merge, tag, release or Zenodo. Author: Shehzad Ahmed.

## What it states

`endogenous_loop_closes_PARTIAL`. From the Stage 1771 primitives, a viable
institutional start and any sequence of named disturbances, under two named
gaps, there is a dated path on which every link of the loop holds at every
date:

- Production to household income: dividends by ownership share, and income
  exhausts output.
- Recognition to contracts: escrow claims by ownership share.
- Saving to financing to production: next capital from investment.
- Saving to ownership: the Stage 1181 saving step (join W1), with full
  concentration on a uniquely most patient type and frozen shares at equal
  patience.
- Ownership to governance: ballot weights are the shares.
- Events, governance and settlement: the disturbance strikes, the Stage 1862
  maintenance action is applied, and the institution stays in K_I and in its
  OWRV viability kernel (join W2).
- The dated price clears the compute market.
- New saving does not exceed investment, and the retained escrow stock stays
  nonnegative while it pays the rest of investment and the institution's
  funding.
- Goods balance with the stock included: consumption, investment, the
  institution's funding and the change in the retained stock use up output.
- Each owner's escrow plus its pro-rata share of the stock covers its share of
  the draw and of the institution's funding.

`loop_closes_flow_form`: under the earlier flow hypothesis (retention covers
the draw and the funding at each date) the conclusion holds from a zero stock,
and each owner's escrow alone covers its share (`FinancedInside`, the per-owner
conclusion of the earlier version). So no earlier conclusion is dropped.

## The retained escrow stock

`retainedStock P R0 e f` is a state variable. It starts at `R0`, fills each
date with retention out of output, and is drawn down by the financing draw
(investment less new saving) and by the institution's funding. Proved, not
assumed:

- output splits exactly into paid-out dividends, wages and retention
  (`payout_split_of_legs`);
- goods balance with the stock's change included (`goodsBalance_of_legs`);
- owner consumption is nonnegative under the primitive condition
  `PayoutCoversSaving` (`ownerConsumption_path`, a separate corollary, not a
  hypothesis of the headline).

## Remaining hypotheses (the open gaps used)

| Name | Content | Source gap | Necessary? |
| --- | --- | --- | --- |
| `hPrice : DatedPriceSlack P` | compute demand at the dated unit-cost price fits capacity at every date | B1 (1079, 1656 price pin) | yes, `priceSlack_of_conclusion` |
| `hSettle : StockSettlement P R0 x0 d` | new saving does not exceed investment, and the retained stock never goes negative | 1105, and the fiscal revenue residual named OPEN in 1862 | yes, `stockSettlement_of_conclusion` |

Standing conditions (not gaps): `Regular P` (positivity, `0 < α < 1`,
`0 < γ < 1`, `δ ≤ 1`, interior shares on the simplex, capacity), a viable
institutional start, and a starting stock `R0`. One institutional budget unit
is read as one unit of output.

## How settlement changed

1. Exact settlement (saving amounts equal investment every date) fails
   whenever two types differ in patience
   (`settlement_forces_equal_patience_NEGATIVE`). The 1771 capital law saves at
   patience out of wealth; the 1771 successor saves at `β/(1+β)` out of
   dividends; along a moving path they agree only at equal patience.
2. The flow form (retention covers the draw and the funding at each date) is
   weaker (`retainedSettlement_of_exact`) and lets ownership move.
3. The stock form used now is weaker again (`stockSettlement_of_flow`): earlier
   retention can pay later draws, as long as the stock stays nonnegative.

Escrow is held pro rata (`esc_i = x_i * retained`), so drawing on it leaves the
1771 share update unchanged. The financing equation that replaced `issueRate`
on the fix branch (`(1 - δ) K γ = I`) fixes the issuance volume to investment,
but at full sale (`lam = 1`) it leaves the share step unchanged, so it is not
reused.

## Not claimed, and so not assumed

- Household optimality (Euler, envelope): needs 1108 with `δ < 1`.
- The kappa level as an equilibrium outcome: saving uses the adopted log value
  `β/(1+β)` (1786). The 1793 clash stays OPEN.
- Governance choosing the rules (Gate D joint fixed point, 1656): the
  maintenance policy, issuance rule and retained and floor rates are fixed.

These three are not hypotheses because the conclusion does not claim what
they would deliver. Adding them unused would not make the theorem stronger.

## Why the 1771 core

1771 builds the path from primitives only. 1656 (via 1321) uses supplied
outcomes and a kernel-selected start. The cores do not meet, so this module
uses 1771 alone.

## Composition (exact)

- 1771 `pairPath_spec`, `successorShares`, `stateOf`, `equilibrium_path_unique`.
- 1181 `patient_concentration` through W1 `successorShares_eq_saveStep`;
  `VotedOwnership.issue_one`, `ConstrainedShares.pathK_succ`.
- 1862 `successor_preserves_viability`, `idle_action_breaks_viability_NEGATIVE`;
  1861 `canonical_institutional_viability`.
- OWRV `Kern`, `kern_inv`, `recursive_iff`, `leave_doomed`.
- 1247 `clearing_of_price`; 1794 `scarcity_unit_cost_NEGATIVE`.

## Witnesses

- `moving_witness`: two types with patience `1/4` and `1/2`, `A = 19/5`,
  `α = 1/2`, `γ = 1/4`, `δ = 9/10`, `K0 = 10000`, shares `1/20` and `19/20`,
  unit-cost price 95, capacity 1, retained rate `1/2`, starting stock zero. The
  institution starts at the canonical state and its budget is wiped at every
  date. Both gaps hold at every date. Retention covers the draw and the funding
  at every date, so the stock never falls and stays nonnegative forever. Exact
  settlement fails. The impatient type's share falls every date and the patient
  type's share tends to one. Capital falls from 10000 and stays above 7000. New
  saving pays about seventy percent of investment and the stock the rest.
- `balanced_witness`: equal patience `1/2`, where exact settlement holds and
  shares are frozen.

## NEGATIVEs

Each keeps every other headline hypothesis (standing conditions, viable
institutional start) and drops one named gap.

- `loop_fails_without_price`: capacity `1/2`. The settlement gap holds;
  demand at the dated price exceeds capacity; the conclusion fails.
- `loop_fails_excess_saving`: `A = 5/2`, `δ = 1/4`. Price and funding hold;
  new saving (one sixth of output) exceeds investment (one tenth); the
  settlement gap and the conclusion fail from every starting stock.
- `loop_fails_retained_short`: `K0 = 100`, starting stock zero. Price and exact
  settlement hold; retention (15) is below the funding (400), so the stock is
  negative at date 1.
- `stock_runs_dry_NEGATIVE`: the moving economy with retained rate `1/10` and
  starting stock 10000. Price clears, saving never exceeds investment, payouts
  cover saving, but retention falls short of the draw plus funding by at least
  800 every date. The stock is at most `10000 - 800 t` and is negative by
  date 13.
- `settlement_forces_equal_patience_NEGATIVE`: exact settlement fails with
  two types of unequal patience (kept from the first form).
- `idle_start_doomed_NEGATIVE`: no institutional strategy starting with the
  idle action is viable (OWRV `leave_doomed` on 1862).

## Observation, not proved here

With fixed compute capacity, `hPrice` bounds capital from above, and the
funding part of `hSettle` needs capital to stay large enough. In the moving
witness capital falls every date but stays above 7000 as ownership concentrates.
A growing economy would eventually make compute scarce at the dated price.
This is not a Lean theorem in this module.

## Not routed through

1186, 1244, 1246, 1665, 1781, 1290, 1880, 1843's appeal condition, 255, 259,
1121, 1146, 1196, 1516, 1596, and 1131's distribution_free NEGATIVE.
