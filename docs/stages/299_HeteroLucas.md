# Stage 299: Heterogeneous Lucas economy with debt

Status: PARTIAL

Lean 4.35 + Mathlib. 5 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`. Two declarations were added in the fix pass below. Their `#print axioms` lines are in the module. Compile and axiom audit of the new declarations are pending.

## Setting
Households `i` own tree shares `θ i > 0` with `∑ θ i = 1`. All have CRRA felicity `c ^ p / p`,
`0 < p < 1`. Besides the tree (asset `j0`, dividend `Y`), any number of other assets, including
one-period debt, trade in zero net supply. Asset prices satisfy the Euler equation at aggregate
consumption `Y`. Plans satisfy position limits (stage 297).

## Results
- `hold_beats_bounded_e`: stage 297 extended to a general reference portfolio `e` (not only the tree).
- `hetero_equilibrium`: markets clear (consumption `θ i * Y` sums to `Y`; endowment portfolios sum to one tree and zero of every other asset), and for every household and every bounded affordable plan the utility gap against holding its share is at most `β ^ n * K` at every horizon and eventually below every `ε > 0`.
- Plus the stage 297 lemmas: `Fv_bound`, `term_bound`, `hold_beats_bounded_plans`.
- `hetero_equilibrium_witness` (fix pass): two households with shares `1 / 2` each, two states, two assets, `β = p = 1 / 2`, aggregate consumption, prices and dividends identically `1`. Every headline hypothesis is proved. The conclusion is obtained by applying `hetero_equilibrium` by name.
- `hetero_equilibrium_NEGATIVE_without_hθ1` (fix pass, NEGATIVE): same model, each household holds a whole tree. Shares sum to `2`. Every other headline hypothesis holds. The hypothesis `hθ1` fails. The conclusion fails because aggregate consumption is `2`, not `Y s = 1`.
- Composition: OPEN. The module imports only Mathlib. It does not import stages 293, 294 or 297. The stage 297 lemmas are restated inside the module.

## Reading
This connects stages 293, 294 and 297. Wilson's result (294) says common CRRA households share
risk linearly, so each one's marginal utility is a fixed multiple of the aggregate. The aggregate
Euler prices are then each household's own Euler prices (the factor `θ i ^ (p-1)` scales out).
So nobody wants to trade debt: everyone holds their share, debt is in zero net supply and goes unused.
Interest-free ownership is an equilibrium, not an imposed restriction.

## Limits
- Common CRRA exponent `p ∈ (0,1)`. Heterogeneous risk aversion is not covered.
- Position limits (sufficient, not general no-Ponzi).
- Prices come from the Euler equation at the aggregate. Uniqueness of equilibrium is not proved.
