# Stage 1292: Debt regime equilibrium

**Status: PARTIAL.** Overlay existence over Stage 1256/1270 equilibria;
whole-domain good-set closure with debt dynamics is Stage 1256's named
remnant, unchanged. Quoted rate with derived participation; a cleared
market rate is named open, not claimed.

## What is proved

- `DebtTerms` toggle present in both arms (allowed, quoted gross rate,
  cap, collateral share), `DebtTermsValid`, cash interest as the Stage
  1291 premium (`interestOn_eq_premium`), retained-after-interest and
  funds-with-debt defined once for the milestone.
- `DebtPathValid`: non-negative stock within cap, successor by net
  borrowing, household holdings inside the economy summing to the
  stock, banned arm identically zero, terminal `debt T ≤ debt 0`
  (no-Ponzi). Lenders are inside the economy, so interest is a
  transfer and no external inflow repeals Stage 1173
  `no_external_funds` beyond the named `netBorrowing` term.
- Overlay funding identity (`funding_identity_debt`,
  `debt_funding_nonneg`): goods plus compute investment equals saving
  plus retained-after-interest plus net borrowing, from Stage 1173
  `Funding`. `banned_unfolding`: the banned arm is definitionally the
  landed identity at Stage 1251 `fundsOf` — the form Stage 1293 turns
  into the restriction theorem.
- Strengthened solvency (cash non-negative and debt within cap)
  preserved through the Stage 1252 stock update
  (`solvency_with_debt_preserved`). Receivables are not collateral, so
  the Stage 1252 recognition gap stays unfundable in both arms.
- Participation derived, not supplied: `Participates β Rd` is
  `1 ≤ β * Rd`, monotone in patience, and type-dependent at patience
  `(1 / 2, 5 / 6)`, `Rd = 3 / 2` (refusal at `3 / 4 < 1`, lending at
  `5 / 4 ≥ 1`), at the valid Stage 1257 two-type witness parameters.
- Arbitrage trichotomy (`arbitrage_trichotomy`): `Rd < Rg` gain
  positive and unbounded in scale; `Rd > Rg` gain non-positive with
  equality only at zero; `Rd = Rg` gain zero at every scale, interior
  borrowing indeterminate without a binding cap.
- `DebtEquilibrium` / `GovernedDebtEquilibrium` overlays and existence
  (`debt_equilibrium_exists`, `governed_debt_equilibrium_exists`) over
  any Stage 1256/1270 equilibrium plus a valid debt path, compute
  investment cash as funding residual. Governance menu, rule and
  channels untouched; debt permission is not a votable constitution
  field. Issuance at the arm's funds via Stage 1257 `gammaIOf`
  (`issuance_at_debt_funds`).

## NEGATIVE results

- `debt_without_cap_unbounded`: quoted rate below the goods return
  with no cap admits no finite optimal borrowing — existence fails,
  not just welfare.
- `rate_above_return_no_debt`: gain-optimal R1 borrowing at a rate
  above the goods return is zero at every date; allowing debt changes
  nothing. The toggle is not automatically active.

## Non-vacuity witness

Two dates, positive debt, two lender types. Terms: allowed,
`Rd = 3 / 2` (interior case, equal to the Stage 1256 witness returns),
cap `1`, collateral share `1 / 2`, valid. Debt path `0 → 1 / 4 → 0`
(borrow `1 / 4` at date 0, repay at date 1, terminal zero), holdings
split `1 / 8` per type at date 1 summing to the stock, interest
`1 / 8` at date 1 paid from retained `1` leaving `7 / 8`, date-0
funds exceeding no-debt funds by exactly `1 / 4`, participation
type-dependent across `(1 / 2, 5 / 6)`. The Stage 1256 stationary
witness economy carries an overlay debt equilibrium at horizon 2 with
this path, every overlay hypothesis discharged.

Deviation from design, stated plainly: the base economy is the Stage
1256 `Fin 1` stationary witness, with the lender side exhibited at two
types. A two-type base path with every regime field discharged is not
claimed; it needs the good-set closure remnant at `Fin 2`.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Terms, including quoted `Rd` | Supplied | `DebtTerms` / `DebtTermsValid` hypotheses |
| Base equilibrium | Supplied | Stage 1256/1270 equilibrium taken as hypothesis for the overlays |
| Debt path | Supplied | Valid path (`DebtPathValid`) taken as hypothesis |
| Participation | Derived | `Participates` is `1 ≤ β * Rd`; monotonicity and type-dependence proved |
| Funding identity | Derived | `funding_identity_debt` from Stage 1173 `Funding` |
| Solvency preservation | Derived | `solvency_with_debt_preserved` through the Stage 1252 update |
| Arbitrage trichotomy | Derived | `arbitrage_trichotomy` |
| Overlay existence | Derived | `debt_equilibrium_exists`, `governed_debt_equilibrium_exists`, over the supplied base and path |
| Banned-arm unfolding | Derived | `banned_unfolding` |
| Rate clearing, welfare ranking, collateral binding (1295), default cascades (1298), household borrowing, convertibility, equity wipeout beyond the Stage 1214 waterfall | Not claimed | Named open or later stages, as above |

## Risks

Not compiled; integrated library build is CI after Stage 1291 integrates
(`import DebtContractPrimitive` resolves then). Fix-forward spots:
`interval_cases`/`norm_num` on the if-defined witness paths,
anonymous-constructor flattening in the witness base equilibrium,
`Fin.sum_univ_two` holdings sum, unused-import lint (all imports used
by qualified name or type).


## Priority 2 hollow headline audit

Status: PARTIAL. The headline is a supplied, projection, consistency or bridge bundle where the name now says so.
It is not a derivation of the supplied objects.
Deriving those objects at one tuple, or proving the sharp form where a margin form is used, is OPEN.

## Backfill audit (witness / NEGATIVE pair)

Check-first: the witness side was already present in strict
form — `debt_regime_witness` applies
`debt_equilibrium_from_supplied_parts` by name at the
witness path. The existing NEGATIVEs
(`debt_without_cap_unbounded`, `rate_above_return_no_debt`)
do not exhibit a same-model failure from dropping one named
hypothesis of that headline, so one NEGATIVE was added:
`debt_path_without_cap_NEGATIVE`. Same witness debt,
holdings and net borrowing at terms identical to
`witnessTerms` except cap `1 / 8` in place of `1`: every
other `DebtPathValid` field holds, the named `debt_cap`
field fails at date `1` (stock `1 / 4`), so `hpath` cannot
be supplied and the overlay headline does not apply.
Additions only; status remains **PARTIAL**, cleared rate
still open, no label upgrade.
