# Stage 646 — VoteContinuity

Status: PARTIAL

File: [`formal/VoteContinuity.lean`](../../formal/VoteContinuity.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 4 linter warnings, not errors).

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
