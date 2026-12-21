# Stage 643 — IncompleteStatePrices

Status: PARTIAL (aligned to the `formal/IncompleteStatePrices.lean` file header, which says PARTIAL; this note previously said PROVED — label mismatch flagged)

File: [`formal/IncompleteStatePrices.lean`](../../formal/IncompleteStatePrices.lean). Axiom audits: 4 qualified `#print axioms` (`IncompleteStatePrices.foc_dir`, `IncompleteStatePrices.state_prices`, `IncompleteStatePrices.state_prices_witness`, `IncompleteStatePrices.state_prices_ho_drop_NEGATIVE`); `evidence/axioms/IncompleteStatePrices.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first two, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

## What it corrects

Stage 551 derived share prices of the form `q = p R` with `p > 0` by inverting `R`, which needs as many firms as states. It then said the incomplete case "fails in general".

That is right about uniqueness of `p` but wrong about existence. Stage 371 (`MultiAssetGEI.state_prices`, accepted) already derives positive state prices at any optimum with any payoffs, for CRRA utility.

## What 643 adds

- **General utility:** any differentiable `u` with `u' > 0`, not only CRRA.
- **Local optimality:** optimality is needed only among portfolios in a neighbourhood of the optimum. This covers a short-sale ban when every holding is positive.
- **Budget condition:** a positive budget replaces stage 371's condition of a positively priced, nonnegative asset.
- **Notation:** stated in 544/551's `pay`, so it plugs into stage 544 (i)–(ii) directly.

## Proof

- **First-order condition** (`foc_dir`): the derivative is zero along every budget-neutral direction.
- **Proportionality** (`m_prop`): this makes marginal values proportional to prices, `m = λq`.
- **Positive multiplier** (`mv_pos`): `λ > 0`, because `m·v⋆ = E[u'(c)c] > 0` and `m·v⋆ = λw`.
- **State prices** (`state_prices`): `p_s = π_s u'(c_s)/λ`.

## Not claimed

- Uniqueness of `p`.
- Spanning: stage 544 (iii) still needs it, which is the inherent limit of incomplete markets.

Limits (actual): `state_prices` assumes differentiability with `u' > 0` on positive consumption, positive beliefs, a positive budget, and an `Optimum` (budget exhausted, positive payoffs, optimality among admissible portfolios in a neighbourhood); existence of such an optimum/equilibrium is not proved here. Uniqueness of the state prices `p` and spanning are not claimed — with incomplete markets `p` need not be unique.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `state_prices`. `state_prices_witness`: two states (`Fin 2`), one firm (`Fin 1`, incomplete markets), beliefs `π = 1 / 2`, log utility, payoff `R = 1` in both states, `q = 1`, `w = 1`, `Adm = univ`, holding `v = 1` (an `Optimum`, checked in the proof: feasible expected utility is `log (v' 0) ≤ 0`); headline applied by name. `state_prices_ho_drop_NEGATIVE`: same model except `q = -1`, with `hu`, `hu'`, `hπ`, `hw` retained and the named hypothesis `ho` dropped (budget not exhausted); no positive `p` represents `q`, since that would require `-1 = p 0 + p 1 > 0`. The model checks non-vacuity of `state_prices` under incomplete markets and the necessity of `ho`; it does not address uniqueness of `p` or spanning.
