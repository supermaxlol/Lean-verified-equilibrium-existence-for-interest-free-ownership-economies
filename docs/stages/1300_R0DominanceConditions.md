# Stage 1300: Conditions for R0 dominance

**Status: PARTIAL.** Sufficient conditions, each with its own
witness; necessity open. Module `R0DominanceConditions`, 17
declarations with qualified `#print axioms`.

## What is proved

- `binding_iff_low_pledgeability`: at positive land value,
  collateral binds (`own + χ * land < sought`) exactly when the
  pledgeability share is below the symbolic threshold
  `(sought - own) / land`. Constants stay symbolic for Stage 1314.
- `r0_investment_gt_of_binding` (headline investment leg): binding
  collateral plus subscriptions covering the amount sought give R0
  investment equal to the amount sought, strictly above R1, gap at
  least the collateral shortfall.
- `aggregate_investment_gap`: pointwise weak dominance with one
  binding operator gives a strict aggregate gap.
- `first_loss_burden_lower`: entrepreneur's loss burden under
  ownership weakly below first-loss burden under debt, strict for
  positive loss below total capital (Stage 1296 transport).
- `default_mass_loss_positive`: positive-mass default state with
  shortfall bounded below gives positive expected loss.
- `r0_dominance_of_conditions`: the three conditions together give
  strictly higher R0 investment and strictly lower first-loss burden.
- Backfill pair: `r0_dominance_backfill_witness` applies the
  headline `r0_dominance_of_conditions` by name at the witness
  numbers; `r0_dominance_backfill_negative_hsub` (NEGATIVE) is the
  same model with the single named hypothesis `hsub` dropped
  (subscriptions `0`), every other headline hypothesis retained,
  and the headline conclusion failing.

## NEGATIVE results

- `conditions_not_necessary`: at pledgeability exactly at the
  threshold, weak R0 dominance holds with equality, outside the
  strict region. Sufficient, not necessary.
- `max_bearer_can_reverse`: largest single loss share can be higher
  under ownership when equity shares are unequal (3/4 against 1/2
  at the witness numbers), even though the first-loss burden is
  lower. "Lower concentration" is a first-loss statement.
- `dominance_not_welfare`: both dominance legs can hold while the
  subscriber's consumption is lower in R0. Pareto needs the
  Stage 1299 consumption-path criterion as an extra hypothesis.

## Witness

Inside the region: own funds 0, χ = 1/4 below threshold 1/2, land
value 2, sought 1, subscriptions 1 — R1 invests 1/2, R0 invests 1.
Loss: cushion 1/2, face 3/2, loss 1 — burden 1/4 against 1/2.
Shock receipts `![1, 2]` at equal mass, default shortfall 1/2,
expected loss positive. Boundaries: χ at threshold (investment
equality), zero loss (incidence equality).

## Supplied vs derived

| Item | Status | Basis |
|---|---|---|
| Own funds, pledgeability `χ`, land value, amount sought, subscriptions | Supplied | Arguments of the investment theorems (Stage 1295 quantities) |
| Land positive, amount sought positive, subscriptions covering the amount sought | Supplied | Named hypotheses where stated |
| Binding collateral / low pledgeability | Supplied as hypothesis in the headline; defined here | `BindingCollateral`, `LowPledgeability` definitions; assumed, not shown to hold in any economy |
| Equity cushion, face, loss size and their bounds | Supplied | Arguments/hypotheses of the incidence leg (Stage 1296 quantities) |
| Shock masses, receipts, default state, shortfall lower bound | Supplied | Arguments/hypotheses of `default_mass_loss_positive` |
| `pledgeabilityThreshold` | Derived (defined here) | `(sought - own) / land`, kept symbolic for Stage 1314 |
| Binding collateral iff low pledgeability at positive land value | Derived here | `binding_iff_low_pledgeability` |
| R0 investment equals amount sought and strictly exceeds R1, gap at least the collateral shortfall; strict aggregate gap | Derived here, on Stage 1295 investment forms | `r0_investment_gt_of_binding`, `aggregate_investment_gap` |
| First-loss burden weakly (strictly, interior) lower under ownership | Derived by transport | Stage 1296 `concentration_first_loss` in `first_loss_burden_lower` |
| Positive expected loss from positive-mass default with shortfall bounded below | Derived here | `default_mass_loss_positive` |
| Three conditions together give both dominance legs | Derived here | `r0_dominance_of_conditions` |
| Conditions not necessary; max-bearer reversal; dominance without welfare | Derived here (NEGATIVE exhibits) | `conditions_not_necessary`, `max_bearer_can_reverse`, `dominance_not_welfare` |
| Necessity of the conditions; that they hold in any real economy; every concentration measure falling | Not derived | Necessity open; no empirical claim; max-bearer leg goes the other way |
| Pareto/welfare ranking from the two dominance legs | Not derived | Needs the Stage 1299 consumption-path criterion as an extra hypothesis; identifying that hypothesis with Stage 1299's criterion is a named remainder, not proved here |

## Built on / not claimed

Stage 1295 `CollateralConstraint`, Stage 1296
`LossIncidenceRegimes`, Stage 1294 `InvestmentEquivalence`
(boundary regression), Stage 361 `ShockSharing` via 1296.
Drafts 1291–1316 are complete and integrate in stage order, so
Stage 1299 precedes this stage on integration; this module still
does not import or cite Stage 1299, and its welfare criterion
remains a named extra hypothesis only, with the identification
remainder named above. The backfill pair was added without a
local compile; its verdict is the CI build. No Pareto ranking,
no claim the conditions hold in any
real economy, no claim about every concentration measure.
