# Stage 848 — IntegratedMonetaryFX (foreign investor receipt, nominal FX, and gross substitutes inside the integrated economy)

Status: **PARTIAL**. Foreign receipt and exchange results are algebra at revenues of an assumed Stage 846 equilibrium. Money stocks and price equations are supplied. Uniqueness and stability use a supplied excess demand and path properties.

File: [`formal/IntegratedMonetaryFX.lean`](../../formal/IntegratedMonetaryFX.lean) (10 audited declarations; imports IntegratedOwnershipEconomy, NetFX, MoneyFX, GrossSubstitutes). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Composes Stage 813 (`NetFX`), Stage 842 (`GrossSubstitutes`), and Stage 844 (`MoneyFX`) directly inside Stage 846's
`IntegratedOwnershipEconomy` so that the foreign investor's required receipt `Q`, nominal price levels and exchange
rates, and price uniqueness/stability operate on assumed integrated-equilibrium revenues and the joint price
space `PFin D G J d₀`.

## Proved

- **Foreign investor required receipt `Q` and `NetFX` at assumed equilibrium revenues
  (`foreign_receipt_on_finset`, `integrated_foreign_receipt`, `integrated_foreign_receipt_in_fx`)**:
  for any enterprise `j` in an integrated equilibrium, operating-date revenues `X d = vd p d (y j)` (and in
  foreign-good units `vd p d (y j) / p (d, gF)` under strictly monotone utility where `p (d, gF) > 0`) are
  non-negative. Given weights `π` on `E.laterDates` with positive expected surplus `M > 0` and required expected
  receipt `Q > 0`:
  1. the least foreign ownership share is `β* = Q / M`, feasible iff `Q ≤ M`, leaving expected domestic retention `M − Q`;
  2. with stranded opportunity cost `0`, ownership never drains foreign exchange in any operating state, whereas
     equal-expected-outflow fixed debt `F = Q` drains foreign exchange strictly iff `X d < Q`;
  3. ownership improves net FX in low-revenue states (`β* X d < Q`), trails in high-revenue states (`Q ≤ β* X d`),
     and has the exact same expected net FX contribution across `E.laterDates`.
- **Cash-in-advance nominal price levels, nominal exchange rates, and finite-horizon fiat worthlessness
  (`integrated_aggregate_spending_pos`, `integrated_cash_in_advance_fx`, `integrated_fiat_worthless`)**:
  under strictly monotone preferences, every goods price is strictly positive and aggregate real spending
  `V d = ∑ i, vd p d (x i)` is strictly positive at every date. Cash-in-advance pins down unique nominal price
  levels `P c d = M c d / V c d`, the law of one price on a traded good `gT` pins down the unique nominal exchange
  rate `e = (M_H / M_F) (V_F / V_H)`, money scaling is neutral on all real integrated-equilibrium quantities, and
  unbacked finite-horizon fiat money has price zero at every date.
- **Exact uniqueness in `PFin` and Lyapunov stability (`eq_of_PFin_smul`, `integrated_gross_substitutes`)**:
  on the joint price space `(D × G) ⊕ J`, any two strictly positive equilibria of a strict-gross-substitutes,
  degree-0-homogeneous excess demand inside `PFin D G J d₀` are identically equal (`pv₁ = pv₂`); and along any
  discrete adjustment path satisfying Walras' law and quantitative revealed preference, squared distance to `pv*`
  never increases, excess demand tends to zero, and every limit point is an equilibrium.

## Not claimed

- That strict gross substitutes holds for arbitrary `OwnershipEconomy` preferences (false in general by Stages 233 and 353).
- Why trades require local currency (cash-in-advance is a stated constraint).
- Positive valuation of unbacked fiat money in an infinite horizon.

## Witness and NEGATIVE (backfill)

Neither was present in the formal file and there is no separate `Witness848` module, so both were added. The note label **PARTIAL** matches the formal header (`Status: PARTIAL. ...`); no label is upgraded.

- **`foreign_receipt_on_finset_witness`** applies `foreign_receipt_on_finset` by name on the two operating dates `Bool` with weights `π = fun _ => 1 / 2`, revenues `X = fun d => if d then 6 else 2` (so `M = 4`) and required receipt `Q = 1` (so `βstar = 1 / 4`), exporting the full least-share and `NetFX` conclusion.
- **`foreign_receipt_on_finset_NEGATIVE`** keeps the same model and weights, dropping the single named hypothesis `hX` (`∀ d ∈ s, 0 ≤ X d`) by taking revenues `X = fun d => if d then 6 else -2`. The other hypotheses still hold (`hπ1`: weights sum to `1`; `hM`: `M = 2 > 0`, and `Q = 1 ≤ M` with `βstar = 1 / 2`), but the no-FX-drain conclusion fails at `false`: `NetFX.nfxOwn (1 / 2) (-2) 0 = -2 < 0`.
