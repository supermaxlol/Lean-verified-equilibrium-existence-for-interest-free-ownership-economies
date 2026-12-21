# Stage 1291 — Debt contract primitive

Label: **PARTIAL** (payoff-shape lemmas proved as stated).
33 declarations, each with `#print axioms` (qualified names).
Module: `DebtContractPrimitive.lean` (integrated; CI compiles the library).

## Question

Milestone 8 compares one restricted economy with
interest-bearing debt banned (R0) and allowed (R1). Debt must
enter as a new contract type in the same economy, with its
payoff shape defined once and agreed to the existing forms,
before any regime equilibrium (1292) or comparison frame
(1293) is stated.

## Results

- `DebtContract` — borrower, lender, principal `P`, gross
  rate `Rd`, maturity date, seniority leg (`Fin 4`: suppliers,
  replacement, debt, owners). `face = Rd * P`,
  `premium = face - P` (Stage 350 shape/premium separation).
- `debtPayoff F R = min F R`, `residual F R = max (R - F) 0`,
  `DebtDefault F R := R < F`.
- `debt_split_agree` — payoff plus residual exhaust receipts
  (Stage 807 `debt_split`, same form, no sixth copy).
- `default_iff` — default iff residual zero and Stage 807
  shortfall positive; `default_iff_payoff_lt`,
  `payoff_eq_face_iff_not_default`.
- `premium_pos` — face = principal + premium; premium
  positive iff `Rd > 1` at positive principal.
- `premium_gain_le_loss` — Stage 350 `lender_gain_le_loss`
  transported: lender gain from a premium ≤ borrower loss.
- `debt_equal_value_equity` — Stage 807 `equal_value` at this
  face: equal-expected-value ownership share exists.
- `default_states_agree` — default states are Stage 807
  `defaults`; shortfall form stated.
- `fixed_claim_incidence_leg` — Stage 1201
  `fixed_claim_incidence_concentrated` lender leg is exactly
  the Stage 807 shortfall at this face.
- Stage 856 gap closed explicitly: `fixed_payout_is_riba`
  (no-default fixed payout `F` is `IsRiba` at price `P < F`),
  `payoff_below_face_iff_default` and `ll_payoff_not_riba`
  (limited-liability payoff is not `IsRiba`; it falls below
  face exactly on default states). "Interest-bearing" in
  Milestone 8 means premium `> 0` with the LL payoff, named
  as such.
- ESC link: `ContractR` / `ObligationR` / `settleR`
  ℝ-amount extension beside Stage 1060 (whose amounts are
  `ℕ` — gap stated, nothing silently coerced);
  `contractR_agrees`, `settleR_agrees` agreement lemmas at
  natural amounts; `debtObligation` / `debt_obligation`
  (borrower pays lender `debtPayoff (face c) R`, sourced at
  maturity).
- `payDebt`, `payOwnerAfterDebt`, `waterfall_debt_exhausts` —
  debt as fourth due in the Stage 1214 waterfall (after
  suppliers and replacement, before owners); extended
  waterfall exhausts receipts up to total dues.
- NEGATIVE `lender_bears_no_production_risk` — `Rd > 1`, no
  default in any state ⇒ lender payoff is the constant face,
  independent of receipts; all receipts variation lands on
  the residual; premium positive.
- NEGATIVE `premium_without_risk` — premium positive while
  lender state-contingency is zero across no-default states,
  contrasted with the Stage 807 equal-value equity share.

## Non-vacuity witness

`witnessContract`: `P = 1`, `Rd = 3 / 2`, face `3 / 2`,
premium `1 / 2`, maturity `1`, debt leg. Receipts `1`:
default, payoff `1`, residual `0`. Receipts `2`: no default,
payoff `3 / 2`, residual `1 / 2`. No-default receipts
`![2, 3]`: payoff constant at face in both states — the
NEGATIVE's hypotheses and conclusion at computed numbers
(`debt_contract_witness`).

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Contract terms (parties, principal, rate, maturity, seniority) | Supplied | Fields of `DebtContract`; hypotheses of the lemmas that use them |
| Payoff, residual, default, premium sign | Derived | `debtPayoff`, `residual`, `DebtDefault`, `premium_pos` as stated |
| Waterfall exhaustion | Derived | `waterfall_debt_exhausts` over the Stage 1214 waterfall |
| `Rd` | Supplied (parameter) | A parameter until Stage 1292; no market or rate formation here |
| Equilibrium, collateral, cascade, welfare | Not claimed | No such claim in this stage |

## Not claimed

Debt optimal/suboptimal for either party (Stages 327/354
record regimes where it is optimal); quoted rate clears;
seniority placement welfare-superior; rollover,
convertibility, equity wipeout beyond the waterfall
(excluded toggles).

## Risks for CI

Not compiled locally (no oleans for imports). Fix-forward
spots: defeq `exact`/`show` steps (`debt_split_agree`,
`debt_equal_value_equity`, witness `show` forms,
`default_states_agree` `rfl`); `IsRiba (D := Fin 1)` named
argument against the section-implicit `D`; matrix-entry
`simp [debtPayoff, hface]` in the witness; atom matching in
`waterfall_debt_exhausts` after the `min_comm`/ring rewrites;
`simpa using` in `premium_pos`; unused-import lint (all six
imports cited by qualified name).

## Backfill audit (witness / NEGATIVE pair)

Check-first: `debt_contract_witness` evaluated the numbers
but did not apply a headline theorem by name, and
`lender_bears_no_production_risk` / `premium_without_risk`
are boundary statements, not a same-model failure from
dropping one named hypothesis. Added one pair around
`lender_bears_no_production_risk`: `lender_no_risk_witness`
applies it by name at `witnessContract` with no-default
receipts `![2, 3]`, and `lender_risk_without_hnd_NEGATIVE`
keeps the same contract with `hP` and `hRd` holding but
receipts `![1, 2]`, where the named hypothesis `hnd` fails
and the constant-face conclusion fails with it. Additions
only; status remains **PARTIAL** as above, no rate formation
or equilibrium claim added.
