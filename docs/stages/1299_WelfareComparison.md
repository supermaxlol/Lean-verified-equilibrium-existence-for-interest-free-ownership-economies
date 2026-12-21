# Stage 1299: Welfare comparison of the regimes

**Status: PARTIAL, headline NEGATIVE.** Exhibits, not a
characterisation. Sufficient conditions for R0 dominance are
Stage 1300; necessity is OPEN.

## Criterion

Pareto dominance on the consumption vector of the two agents in
each exhibit (operator and funder). Log utility is strictly
increasing, so consumption Pareto dominance is utility Pareto
dominance for the restricted economy's households. No cardinal
aggregation across agents. Governance payoff channels are not
welfare and are not used. Boundary results (Stages 354, 327,
321) carry their own criteria and are labelled boundary
transports.

## Results

- `r0_pareto_dominates_exhibit`: Stage 1295 witness numbers
  (land `(0, 2)`, pledgeability `1/2`, sought `1/2`, gross
  return `3/2`). Zero-land operator invests `0` in R1, `1/2` in
  R0 (cited from `collateral_witness`). Base consumption `1`
  each, funder profit share `2/3`: R0 consumption `(5/4, 1)`,
  R1 consumption `(1, 1)`. R0 Pareto-dominates; funder exactly
  compensated, operator strictly better.
- `r1_pareto_dominates_exhibit`: borrower with land `2`, bound
  `1`, R1 investment `1/2`; principal `1/2`, gross rate `5/4`,
  face `5/8`, output `3/4`. R1 consumption `(9/8, 9/8)`. In R0
  no subscription saving is offered, investment `0`, consumption
  `(1, 1)`. R1 Pareto-dominates. The funder's participation
  difference (lends, does not subscribe) is supplied, not
  derived; Stage 354 is the boundary result behind it.
- `welfare_comparison_witness`: both directions computed at the
  same gross return `3/2` and amount sought `1/2`, so the flip
  is not a return or scale difference.

## NEGATIVE

- `no_general_ranking` (headline): conjunction of the two
  exhibits, with Stage 1294 equivalence and Stage 1296
  equal-total-loss legs cited. "Interest-free is better" is not
  a theorem without conditions; neither is its converse. When
  nothing binds the arms coincide (1294) and total loss is
  identical (1296), so ranking turns on what binds: collateral,
  participation, assignment.
- `ranking_needs_criterion`: boundary transports in their own
  economies/criteria — Stage 285 `debt_zero_unique` and Stage
  270 `fixed_claim_strictly_worse` (common homothetic: debt
  costly), Stage 354 `hetero_crra_debt_traded` (heterogeneous
  CRRA: bond traded), Stage 327 `debt_optimal` (MLRP: debt
  shape optimal), Stage 321 `debt_beats_share` (moral hazard:
  debt beats profit-sharing at equal lender payment).
  Preference and friction assumptions are load-bearing.

## Built on

Stage 1294 `InvestmentEquivalence`, Stage 1295
`CollateralConstraint`, Stage 1296 `LossIncidenceRegimes`
(Stage 1291 `debtPayoff`/`residual` through its imports),
Stages 285, 270, 354, 327, 321 at the boundary. All citations
grep-verified against `formal/` and the 1294–1296 drafts.

## Supplied vs derived

| Item | Supplied/Derived | Source/notes |
|---|---|---|
| Base consumption | Supplied |  |
| Gross return | Supplied |  |
| Profit share | Supplied |  |
| Gross rate in exhibit two | Supplied |  |
| Funder participation difference in exhibit two | Supplied |  |
| Investment in each arm | Derived | Stage 1295 |
| Output | Derived |  |
| Consumption vectors | Derived |  |
| Both Pareto comparisons | Derived |  |

## Not claimed

Any ranking at other parameters; any cardinal welfare
comparison; derivation of the participation difference; any
number about a real economy. One date, two agents,
deterministic output per exhibit.

## Backfill pair

- `witness_no_general_ranking_backfill`: headline
  `no_general_ranking` applied by name at the two exhibits,
  with the Stage 1294/1296 legs.
- `negative_pareto_without_strict_backfill`: NEGATIVE dropping
  the named strict leg of `ParetoDominates` (some agent
  strictly better) on the same exhibit-one R1 consumption
  vector against itself: weak leg holds for every agent, no
  Pareto dominance.
- Additions only; label stays PARTIAL, headline NEGATIVE, no
  weakening or upgrade. Not compiled in this round; CI is the
  verdict.
