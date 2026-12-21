# Stage 646 — VoteContinuity

Status: PARTIAL

File: [`formal/VoteContinuity.lean`](../../formal/VoteContinuity.lean). Axiom audits: 7 qualified `#print axioms` (`VoteContinuity.budget`, `VoteContinuity.optimal`, `VoteContinuity.clears`, `VoteContinuity.v_cont`, `VoteContinuity.foreseen_equilibrium`, `VoteContinuity.foreseen_equilibrium_witness`, `VoteContinuity.foreseen_equilibrium_hvpos_drop_NEGATIVE`); `evidence/axioms/VoteContinuity.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 5, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Settles:** the hypothesis stage 645 left open — a family of price equilibria indexed by the anticipated design, continuous in it — for log holders under spanning. With 645 this closes 514's different-beliefs case in that setting.

## Setting

- As many firms as states. The payoff matrix `Rm τ` is continuous in the anticipated mixture `τ` and invertible for every `τ`. The voted firm's column is the design mixture; the other columns are fixed.
- Share supply `X0`. Log households with savings `S h > 0` and beliefs `π h`, positive and summing to one.

## Results

1. **The candidate** (stages 528/536/544/644):
   - payoffs `c = W(Rt τ)`;
   - share prices `q = Σ (P/Rt) Rm`;
   - portfolios `v = Rm⁻¹ c`.
2. **`pay_v`, `budget`, `optimal`, `clears`:** at every `τ` this is an equilibrium. Each portfolio pays `c`, costs exactly `S h`, beats every positive-payoff portfolio on the budget, and holdings add up to `X0`. By 644 it is also the only payoff allocation.
3. **`c_cont`, `v_cont`:** payoffs and portfolios are continuous in `τ`, using `M⁻¹ = det⁻¹ · adjugate`.
4. **`foreseen_equilibrium`:** stage 645 applies with incomes `c + v_j0 (D − Rm j0)` and weights equal to holdings of the voted firm. A design mixture exists that is the holding-weighted median of the favourites at the equilibrium that anticipates it.

## Hypotheses kept

- Incomes under each design are positive along the family.
- Holdings of the voted firm are positive along the family.
- The two designs differ in some state.

All three can be checked for given data.

## Still OPEN

- General CRRA holders: the equilibrium is not explicit, so its continuity in `τ` is not proved.
- Incomplete spanning.

Limits (actual): `foreseen_equilibrium` assumes entrywise continuity of `Rm` (`hRm`), invertibility at every `τ` (`hdet`), positive beliefs (`hπ`), positive incomes under both designs along the family (`hA`, `hB`), positive holdings of the voted firm (`hvpos`) and designs differing in some state (`hD`); it does not itself assume `S h > 0`, beliefs summing to one, or `Rt > 0` (those are hypotheses of `budget`/`optimal`/`clears`). General CRRA holders and incomplete spanning remain OPEN (above).

## Witness and NEGATIVE

`foreseen_equilibrium_witness`: one state/firm and one holder (`Fin 1`), `Rm = fun _ => 1`, `X0 = S = π = 1`, designs `1` and `2` (incomes `1` and `2`, holdings `v = 1`); `foreseen_equilibrium` applied by name. `foreseen_equilibrium_hvpos_drop_NEGATIVE`: same matrix, savings and beliefs with supply flipped to `X0 = fun _ => -1` and designs `-1`, `-2` so `hA`/`hB`/`hD` are retained (incomes `1` and `2`) but `hvpos` is dropped (`v = -1`); with a single holder of weight `-1` the two median inequalities cannot both hold. The witness is a one-holder toy: it does not exhibit disagreement between holders, which remains as proved in the headline itself.
