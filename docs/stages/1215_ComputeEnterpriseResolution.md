# Stage 1215: ComputeEnterpriseResolution: resolving the failed enterprise

**Status: PARTIAL.** One enterprise plus one-step contagion. The trigger
rule, Stage 1214 waterfall, Stage 1210 values and link structure are
supplied. Integrated in v2.31, compiled in the library; CI compiles the integrated library.

## What is proved

Failure has three distinct triggers: balance-sheet insolvency (dues
above enterprise value), illiquidity (dated need above cash), and
non-viability (Stage 1156's cumulative criterion): and resolution
differs by trigger: top up, liquidate against register resale value,
transfer to new owners, or write off. Fixed dues appear only as the
boundary comparison that creates default and contagion; no debt
instrument or interest payment is introduced as a financing leg.

- `resolution_trigger_criteria`: each trigger exhibited holding without
  the others (insolvent-but-liquid, illiquid-but-solvent,
  non-viable-but-solvent-and-liquid), and every non-viable path has a
  first failure date with the binding constraint named (Stage 1156
  `failure_date`, named arguments).
- `continuation_vs_liquidation`: continuation dominates iff
  going-concern value net of required top-up exceeds liquidation
  proceeds; liquidation leg is Stage 1148 resale accounting
  (`resale_proceeds_and_loss`: resold units leave the serviceable
  stock, seller's loss borne by owners by share), scrapped units retire
  at zero running value (`scrapped_units_must_retire`), claims reconcile
  with the serviceable stock (`claims_reconcile`). No ghost `Kc`.
- `limited_liability_accounting`: owner loss capped at equity value
  (`CycleResolution.limitedLoss`), excess is write-off
  (`writeOff_eq_zero_iff` coverage condition), capped loss plus
  write-off is the whole owner loss (`limited_split`), assets plus
  write-offs equal dues plus residual, and Stage 1214's waterfall
  assigns the shortfall across supplier/replacement/owner legs without
  changing its total (`waterfall_exhausts`). Limited liability shifts
  loss, signed; never deletes it.
- `contagion_form`: fixed-dues link defaults downstream iff upstream
  shortfall exceeds downstream slack (`DebtCascade.contagion_iff`),
  default pays next strictly less than face (`default_passes`);
  pure-equity links pay at most receipts (`own_never_defaults`),
  transmit proportional loss without cut-off and never pay out more
  than earned upstream (Stage 1203 `ownership_vs_debt_links`).
- `zombie_continuation_cost`: continuing a non-viable enterprise burns
  reserve at least at the upkeep floor per date (reserve after `T`
  dates at most opening less `T` times floor, strict one-date burn),
  eventual write-off weakly larger at the lower delayed asset value,
  fixed dues amplify residual dispersion
  (`SolvencyByConstruction.leverage_amplifies`). Forbearance is a
  transfer from future claimants to current ones, quantified.
- `transfer_resolution`: subscription transfer at post-write-off value
  preserves register capacity, claims reconcile, old owners bear the
  value decline by share (`ComputeClaims.claims_conserve`), fair-price
  entry gains exactly nothing at issue (Stage 1210
  `issue_price_anchor`), subscribed funds bounded by allocated saving
  plus retained reserve (Stage 1207
  `subscriptions_cannot_exceed_saving`). Resolution without
  liquidation, conditions stated.
- `resolution_not_restoration` (NEGATIVE): dues above assets leave a
  positive write-off under every outcome (continue/liquidate/transfer)
  and dues cannot be paid from assets alone; the cap shifts exactly
  the excess over equity; unlimited liability can halt the cycle only
  by making owners bear losses beyond equity
  (`CycleResolution.unlimited_liability_can_stop`).
- `liquidity_secondary_resolution_composition`: aggregate liquid
  wealth below the dated need is the illiquidity trigger. No Stage
  1211 call schedule bounded by liquid wealth meets that need.
  Stage 1213 secondary trade creates no funding top-up. The
  write-off stays positive under every resolution outcome.
- `bailout_is_transfer` (NEGATIVE): rescue counted in compute
  investment is bounded by saving plus retained cash (Stage 1173
  `funding_identity`: no investment from outside the economy),
  making claimants whole costs exactly the shortfall, and no priority
  order pays every leg in full from short receipts (Stage 1214
  `priority_not_elimination`).

## Supplied vs derived

Supplied: trigger rule, waterfall, values, link structure, register
and budget paths, top-up amount. Derived: trigger separation,
continuation criterion, loss-cap accounting, contagion form,
forbearance cost, transfer conditions.

## Corrections to design (flagged)

- Stage 1211 is imported. The composition theorem applies
  `call_cannot_extract_beyond_liquid` at the dated need. The
  continuation top-up is still supplied, not cleared.
- Stage 1213 is imported. The composition theorem applies
  `secondary_creates_no_funding`. The transfer fair-price anchor is
  still Stage 1210's `issue_price_anchor` (primary-issue form), not a
  secondary price. That price binding remains OPEN.
- Stage 1192 stochastic failure mass / `failure_date_stochastic` not
  restated; the deterministic first-failure-date leg is cited instead.
  Designed 1205 recovery-versus-restoration cited as design only in
  the NEGATIVE's framing, not as a integrated theorem.
- `CycleResolution.limitedLoss` caps at gross output `N j * out j`
  (Stage 402's equity-value proxy), instantiated at `J = Unit` for the
  single enterprise; the assets/dues/residual identity is stated
  alongside so the cap's shifted amount is visible in both forms.

## Limits

One enterprise, one-step contagion; system resolution regime (joint
resolution, recognition/appeals, trigger-rule governance) is Wave
8/9/10. Legal enforceability of write-offs and claimant acceptance are
stated, not modelled as equilibrium. Manifest/lakefile/axiom-log
entries follow CI confirmation.


## Backfill witness/NEGATIVE (not compiled locally)

Check-first found no witness/NEGATIVE pair in the formal module or
this note. Added `resolution_not_restoration_witness` (assets `8`,
dues `10`, loss `5`, equity `3`; headline applied by name) and
`resolution_not_restoration_NEGATIVE_dropping_hshort` (same model,
dues `8`, dropping the named hypothesis `hshort : assets < dues`;
`hexcess` retained, positive-write-off leg fails), with qualified
`#print axioms` for both. Declaration count corrected to 15
(13 before, +2). Status remains PARTIAL; no label upgrade. These
additions were not compiled locally; CI is the verdict.
