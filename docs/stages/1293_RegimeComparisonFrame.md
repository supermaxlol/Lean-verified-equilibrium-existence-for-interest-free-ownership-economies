# Stage 1293: Regime comparison frame

**Status: PARTIAL.** The restriction theorem, converse lift, value
preservation and incidence comparison are proved as stated. The
replacement map is defined at the level of the base path and funding
residual; that the replaced path clears with moved issuance and vote
weights is exactly what the NEGATIVE shows need not hold.

## What is proved

- `Regime` / `SameEconomy`: parameters, menu, domain bounds and
  horizon shared; the two arms' `DebtTerms` differ only in `allowed`,
  with quoted rate, cap and collateral share equal. "Same economy" is
  a predicate with a field per control.
- `same_economy_shadow_rate`: cash interest on any stock is the same
  number in both arms; banning debt does not redefine its price.
- `restriction_recovers_r0` (load-bearing): in a banned-arm debt
  equilibrium, debt and net borrowing vanish, funds are Stage 1251
  `fundsOf` saving and retained, the overlay funding identity is the
  landed identity `alloc + invComputeCash = savings + retained`, and
  issuance at the arm's funds is the landed Stage 1257 `gammaIOf`
  rate. The base is a Stage 1256 endogenous equilibrium verbatim.
- `restriction_governed_recovers_r0`: governed form over Stage 1270.
- `r0_lifts_to_banned`: any Stage 1256 equilibrium lifts to a
  banned-arm debt equilibrium with the zero debt path. Banned arm and
  landed economy coincide in both directions.
- `replacementShare` / `replacement_preserves_value`: the equal-value
  equity share (Stage 807 `equal_value` in closed form) lies in
  `[0, 1]` and preserves expected payment and Stage 1210 state-price
  equity value exactly.
- `replacement_changes_incidence`: fixed claimant's loss is exactly
  the Stage 807 shortfall, positive exactly on default states
  (Stage 1201); equity pays weakly less at or below the flip point
  `D / α`, weakly more above it.
- `equityReplacement` / `replacement_funding_gap`: replacement on the
  same base path changes compute investment cash by exactly net
  borrowing minus cash interest, date by date.

## NEGATIVE

`replacement_not_equilibrium_map`: equal initial value does not imply
equal equilibrium. At the Stage 1292 witness the replacement changes
date-0 compute investment cash by the `1 / 4` borrowed; a binding
vote cap flips the used issuance rule `1` to `1 / 2` with different
issued successors (Stage 1257 `vote_cap_changes_rule`). Stage 1294's
equivalence must be proved through the funding identity, not read
off the replacement map.

## Witness

Stage 1292 witness economy in both arms (`SameEconomy` at horizon 2).
Replacement share for face `3 / 2` on receipts `1`, `2` at equal
weights is `5 / 6` (expected payments `5 / 4`, `3 / 2`); state
payoffs differ in both states (`5 / 6` vs `1`; `5 / 3` vs `3 / 2`).
Replacement has zero debt, same base, date-0 compute cash lower by
exactly `1 / 4`.

## Built on

1292 `DebtRegimeEquilibrium`, 1291 `DebtContractPrimitive`, 1270
`GovernedEconomyFinite`, 1256 `EndogenousFiniteHorizonExistence`,
807 `ShockIncidence`, 1201 `ComputeLossIncidence`, 1210
`RiskAdjustedComputeEquityValuation`, 1257 `OwnershipShareMap`,
1251 funds form. All citations grep-verified in `formal/` (1291/1292
in drafts).

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Shared parameters, menu, domain bounds, horizon (`par`, `menu`, `b`, `T`) | Supplied | Shared arguments of `SameEconomy` and the comparison theorems, identical by construction |
| The two arms' terms (`terms0`, `terms1`) and their equalities | Supplied | `SameEconomy` fields: `allowed` differs by regime flag; quoted rate, cap and collateral share equal — hypotheses, not derived |
| Banned-arm (governed) debt equilibrium, with `terms.allowed = false` | Supplied | Hypothesis `eq` / `hbanned` of `restriction_recovers_r0` and `restriction_governed_recovers_r0` |
| Base Stage 1256 equilibrium, banned terms, non-negative cap | Supplied | Hypotheses `base` / `hbanned` / `hcap` of `r0_lifts_to_banned` |
| State weights, receipts, face (`π`, `R`, `D`) and their sign/positivity conditions | Supplied | Hypotheses of `replacement_preserves_value` (`hπ`, `hR`, `hD`, `hE`) |
| R1 equilibrium and non-negative cap for the replacement | Supplied | Hypotheses `eq` / `hcap` of `equityReplacement` and `replacement_funding_gap`; base path carried over unchanged by definition |
| Equal cash interest across arms (shadow rate) | Derived | `same_economy_shadow_rate` from the supplied rate equality |
| Restriction to R0: zero debt and net borrowing, landed funds, funding identity and issuance rate | Derived | `restriction_recovers_r0`, `restriction_governed_recovers_r0` |
| Converse lift to a banned-arm equilibrium with zero debt path | Derived | `r0_lifts_to_banned` |
| Replacement share in `[0, 1]`, expected-payment and state-price value preservation | Derived | `replacementShare`, `replacement_preserves_value` under the supplied sign conditions |
| Incidence change: shortfall loss on default states, flip-point comparison | Derived | `replacement_changes_incidence` |
| Funding gap of the replacement (net borrowing minus cash interest) | Derived | `replacement_funding_gap` |
| That the replaced path clears with moved issuance and vote weights; investment coincidence in general; welfare ranking; a cleared rate | Not claimed | The NEGATIVE `replacement_not_equilibrium_map` shows the first need not hold; the rest are Stage 1294 / 1299 / open from 1292, as below |

## Not claimed

Investment coincidence in general (1294, with rate condition),
welfare ranking (1299), cleared rate (open from 1292). Debt
permission is not a constitution field; governance controls are
identical across arms by `SameEconomy`.

## Risks

Not compiled: no oleans for the import chain locally (1291/1292 are
drafts), CI compiles the integrated library. Fix-forward spots: projection
defeq in `equityReplacement` funding/`replacement_funding_gap`
`show`; `Finset.mul_sum` direction in `replacement_preserves_value`;
matrix-entry `norm_num` in the witness share computation;
`norm_num [witnessDebt]` simplification shape for the successor
equation in the NEGATIVE and witness; unqualified
`ComputeEquilibriumParams` via `open DynamicComputeEquilibriumState`
(1292 relies on transitive opens — check there too); unused-import
lint (all five imports cited by qualified name).

## Backfill audit (witness / NEGATIVE pair)

Check-first: `regime_comparison_witness` applied
`replacement_funding_gap` by name but not the load-bearing
headline `restriction_recovers_r0`, and
`replacement_not_equilibrium_map` shows a stronger claim
failing rather than dropping one named hypothesis. Added
one pair around `restriction_recovers_r0`:
`restriction_recovers_r0_witness` applies it by name to the
banned-arm replacement of the Stage 1292 witness
equilibrium (debt and net borrowing vanish), and
`restriction_without_hbanned_NEGATIVE` keeps the same
witness equilibrium in the allowed arm, where the named
hypothesis `hbanned` fails and the zero-debt conclusion
fails with it (stock `1 / 4` at date `1`). Additions only;
status remains **PARTIAL**, replacement clearing with moved
issuance/vote weights still not claimed.
