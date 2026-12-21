# Stage 1167: Compute-augmented production

Module: `formal/ComputeAugmentedProduction.lean`
Namespace: `ComputeAugmentedProduction`
Status: **PARTIAL** (relabelled from PROVED). Production function objective only. Quantities are supplied parameters. No quantity is chosen. No clearing is proved. Net output is Stage 1168.
Equilibrium not claimed. Label mismatch flagged: the formal header
still says **PROVED** (production-function objective only) while this
note says **PARTIAL**; the note is not upgraded to match the header.
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them.

## Question

Through Stage 1166 compute is a consumption/spending good (Stage 1146's
taste share `θ`) or a standalone industry. Goods production
`FactorPrices.output A α K L = A * K ^ α * L ^ (1 - α)` has no compute
argument. Wave 3 begins: what is goods output when compute is a productive
input, and what are its factor payments?

## Model

`Y A α γ K L C = A * K ^ α * L ^ (1 - α - γ) * C ^ γ`, with `0 < α`,
`0 < γ`, `α + γ < 1`: exponents positive, summing to one. `C` is
dispatched serviceable compute (Stage 1151's quantity), not installed
stock; the dated identification is for later clearing stages.

Supplied: `A`, `α`, `γ`, factor quantities `K`, `L`, `C`.
Derived: output, marginal products `rentC` / `wageC` / `rC`, Euler split.

## Results (16 audited declarations)

- `output_pos`: output positive at positive factor quantities.
- `homogeneous`: constant returns in `(K, L, C)` jointly.
- `prices_pos`: all three marginal products positive.
- `factor_shares`: each factor paid its marginal product receives exactly
  its exponent share: `rentC * K = α * Y`, `wageC * L = (1 - α - γ) * Y`,
  `rC * C = γ * Y`. `rC_eq`: `rC = γ * Y / C`.
- `euler_augmented`: marginal-product payments exhaust output, extending
  `FactorPrices.euler`. Shares re-split; they do not stack.
- `euler_augmented_extends_factor_prices` (composition with Stage
  1005): at shared `A`, `α`, `K`, `L`, `C` with `0 < α`, `0 < γ`,
  `α + γ < 1` and positive quantities, the three-factor Euler
  identity and positive three-factor prices hold; at `γ = 0`,
  `rentC` and `wageC` are exactly `FactorPrices.rent` and
  `FactorPrices.wage`, `rC = 0`, the augmented payments exhaust
  `FactorPrices.output A α K L`, and the two-factor payments
  exhaust that same output by `FactorPrices.euler` applied, with
  positive two-factor prices by `FactorPrices.prices_pos` applied.
  Satisfiable, for example `A = K = L = C = 1`, `α = γ = 1 / 4`.
- `hasDerivAt_K` / `hasDerivAt_L` / `hasDerivAt_C`: marginal products are
  the partial derivatives, by the Stage 1005 pattern.
- `rC_strictAntiOn_C`: marginal product of compute strictly diminishing
  in `C`.
- `recovers_factor_prices`: at `γ = 0`, `C > 0`, output is exactly
  `FactorPrices.output A α K L`: identity, not a limit. (The `C = 1`
  normalisation does not recover two-factor output when `γ > 0`, since
  the labour exponent has already moved; only `γ = 0` does.)
- `no_compute_no_output` (NEGATIVE): `γ > 0` and `C = 0` give `Y = 0`
  while two-factor output at the same `K`, `L` is positive. Essential
  compute: the pre-1167 economy is a special case only at `γ = 0`, not
  at `C = 0`. Compute is not a pure add-on to Stage 1131 output.
- `shares_must_resplit` (NEGATIVE, payment side): wage bill
  `(1 - α - γ) * Y` is strictly below the two-factor share `(1 - α) * Y`
  and compute payments are positive, so factor payments cannot carry
  over unchanged; equilibrium must be re-solved.
- `witness1167_prices_pos` — concrete witness (`A = K = L = C = 1`,
  `α = γ = 1/4`) applying `prices_pos` by name.
- `negative1167_dropping_hγ` (NEGATIVE) — dropping named hypothesis
  `hγ` (`0 < γ`): `γ = -1/4` with `α + γ < 1` retained, compute
  marginal product `-1/4`, prices not all positive.

## Built on

Stage 1005 `FactorPrices`, imported and applied: `output` in
recovery at `γ = 0` and in the NEGATIVE, `euler` and `prices_pos`
in `euler_augmented_extends_factor_prices` at the same `A`, `α`,
`K`, `L` as the augmented identity. The two-factor `homogeneous`,
`hasDerivAt_K` and `hasDerivAt_L` are the pattern for the
three-factor proofs; they are not cited as dependence. Stage 1131's economy and
Stage 1147/1151's compute stock/dispatch are the intended setting but are
not imported: no result here cites them, and the dated identification of
`C` belongs to later stages. No existing module has compute in goods
production; `output` was two-factor.

## Not claimed

Any equilibrium: no factor quantity chosen, no price clearing, resource
cost of compute not deducted from goods output (Stage 1168).
Cobb–Douglas essentiality of compute is a modelling choice, flagged;
relaxing it is a later substitution question. Any number about a real
economy.

## Batch F hollow audit

PARTIAL: proved for the production function objective only. Factor quantities are supplied parameters. No quantity choice or clearing is proved.
