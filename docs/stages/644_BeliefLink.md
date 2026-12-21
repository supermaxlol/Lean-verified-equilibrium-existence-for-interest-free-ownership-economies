# Stage 644 — BeliefLink

Status: PARTIAL

Scope check: Says 528's market is no longer an assumption, yet equilibrium optima and clearing are assumed. The claims below are limited to what the Lean states.


File: [`formal/BeliefLink.lean`](../../formal/BeliefLink.lean). Axiom audits: 6 qualified `#print axioms` (`BeliefLink.log_price`, `BeliefLink.span_inj`, `BeliefLink.wealth_eq`, `BeliefLink.price_eq`, `BeliefLink.log_price_witness`, `BeliefLink.log_price_hπ1_drop_NEGATIVE`); `evidence/axioms/BeliefLink.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first four, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Closes:** two items, under spanning.
- Stage 528: "the log-utility portfolio rule is taken as the model here, not derived from stage 522's economy, and linking the two is open."
- Stage 536: "that stage 522's prices have this form remains OPEN."

## Setting

- Households buy firm shares `v h` at prices `q`, for any payoff matrix `R s j`.
- Each household has log utility and beliefs `π h` (positive, summing to one).
- Each spends its savings `S h > 0` and is at an interior optimum (stage 643's `Optimum`; a short-sale ban is allowed when holdings are positive).
- Payoffs clear: `∑_h pay(v h) s = Rt s · ∑ S`.
  - If share markets clear against a supply `X0`, then `Rt s = pay R X0 s / ∑ S`.

## Results

1. **`log_price`** (no spanning needed): `q j = ∑_s (S_h π_h(s) / c_h(s)) R s j`. So each household follows the log rule `c = Sπ/p_h` at its own state prices `p_h`. The proof uses stage 643's first-order condition; for log utility the multiplier is exactly `1/S_h`.
2. **`span_inj`:** with spanning, state prices representing `q` are unique (sum-of-squares argument).
3. **`common`:** so with spanning, all households have the same state prices.
4. **`wealth_eq`:** every household's payoff equals stage 528's `W Rt S π h s`.
5. **`price_eq`:** the common state prices are exactly `P s / Rt s`.

## Consequence

Under spanning, stage 528's market is the equilibrium outcome of the firm-share economy with log households. It is no longer an assumption. This carries over to everything built on 528: its exact growth results, 535's expected selection, and 545's almost-sure selection.

## Not claimed

- **Without spanning:** (1) still holds household by household, but state prices can differ across households and 528's formula can fail.
- **Equilibrium existence:** not proved here; it is assumed.

Limits (actual): `log_price` assumes beliefs summing to one, positive savings and a stage-643 `Optimum` for the household; `common`/`wealth_eq`/`price_eq` additionally assume spanning, positive beliefs and savings for every household, an `Optimum` for each, and (for the last two) payoff clearing. Equilibrium existence is assumed, not proved, and without spanning the common-state-price and stage-528 wealth conclusions can fail.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `log_price`. `log_price_witness`: two states (`Fin 2`), one firm (`Fin 1`, no spanning), payoff `R = 1`, `q = 1`, savings `w = 1`, `Adm = univ`, holding `v = 1`, log utility, beliefs `π = 1 / 2` (an `Optimum`, checked in the proof); headline applied by name. `log_price_hπ1_drop_NEGATIVE`: identical model except `π = 1`, with `hw` and `ho` retained (expected utility `2 * log (v' 0) ≤ 0` on the budget set) and the named hypothesis `hπ1` dropped (beliefs sum to `2`); the formula's right-hand side is `2 ≠ q = 1`, so the conclusion fails. The model checks non-vacuity of `log_price` without spanning and the necessity of `hπ1`; it does not instantiate the spanning composition `span_inj`/`common`/`wealth_eq`/`price_eq`.
