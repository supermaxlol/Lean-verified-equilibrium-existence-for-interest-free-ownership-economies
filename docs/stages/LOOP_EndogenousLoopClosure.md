# Loop theorem: one theorem for the whole loop

Module: `EndogenousLoopClosure.lean` (`formal/`). Label: **PARTIAL**.
Branch only; no merge, tag, release or Zenodo. Author: Shehzad Ahmed.

## What it states

`endogenous_loop_closes_PARTIAL`. From the Stage 1771 primitives, a viable
institutional start and any sequence of named disturbances, under three named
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
- The dated price clears the compute market, goods clear, and owners' escrow
  covers the institution's funding.

## Remaining hypotheses (the open gaps used)

| Name | Content | Source gap | Exact form |
| --- | --- | --- | --- |
| `hPrice : DatedPriceSlack P` | compute demand at the dated unit-cost price fits capacity at every date | B1 (1079, 1656 price pin) | `datedPrice_clears_iff`: equivalent to the dated price clearing |
| `hSettle : SettlementMatchesInvestment P` | saving amounts issued as claims equal investment at every date | 1105 | `goodsClear_iff_settlement`: equivalent to goods clearing |
| `hFund : RetainedFundsAdministration P x0 d` | retained pool covers the maintenance funding at every date | fiscal revenue, named OPEN in 1862 | one budget unit read as one unit of output |

Standing conditions (not gaps): `Regular P` (positivity, `0 < α < 1`,
`0 < γ < 1`, `δ ≤ 1`, interior shares on the simplex, capacity), and a
viable institutional start.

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

## Witness

`loop_witness`: two types with equal patience `1/2`, `A = 3`, `α = 1/2`,
`γ = 1/4`, `δ = 1/2`, `K0 = 10000`, shares `1/4, 3/4`, unit-cost price 75,
capacity 1, retained rate `1/10`. The institution starts at the canonical
state and its budget is wiped at every date. All three gaps hold together.
The institution's date advances every period and its budget is refilled. The
economy is balanced: capital stays at 10000 and shares stay put.

## NEGATIVEs

- `loop_fails_without_price`: capacity `1/2`. Settlement and funding hold;
  demand at the dated price exceeds capacity; the conclusion fails.
- `loop_fails_without_settlement`: `A = 5/2`, `δ = 1/4`. Price and funding
  hold; saving is one sixth of output, investment one tenth; the conclusion
  fails.
- `loop_fails_without_funding`: `K0 = 100`. Price and settlement hold; the
  retained pool is 15 against funding 400; the conclusion fails.
- `settlement_forces_equal_patience_NEGATIVE`: with two types, `hSettle`
  fails whenever patience differs. On this core, exact settlement and moving
  ownership cannot hold together.
- `idle_start_doomed_NEGATIVE`: no institutional strategy starting with the
  idle action is viable (OWRV `leave_doomed` on 1862).

## Observation, not proved here

With fixed compute capacity, `hPrice` bounds capital from above, while `hFund`
with constant administrative cost needs capital not to shrink. With exact
settlement the economic map is linear in capital, so a path meeting all three
is balanced. This is why the witness economy is stationary. It is not a Lean
theorem in this module.

## Not routed through

1186, 1244, 1246, 1665, 1781, 1290, 1880, 1843's appeal condition, 255, 259,
1121, 1146, 1196, 1516, 1596, and 1131's distribution_free NEGATIVE.
