# Stage 1348: EndogenousFactorAndGoodsPrices — the input price vector derived

**Status: PARTIAL.** Milestone 7 price leg, vector half. The
input price vector `q` that Stage 1174 and the Stage 1320 draft
take as supplied is derived here as the goods price vector of
an input-producing network, and goods, labour and compute clear
at that vector. Integrated in v2.32. Not compiled in this backfill
round (no local compile run); CI compiles the integrated library.

## Objective and division of labour with Stage 1320

The closure-map verdict for 1348 was "new": unit-cost price pin
only (1247/1255), vector input-price formation absent, wages,
rents, energy and input prices to be derived. Stage 1320
(draft, `EndogenousFactorPriceClearing`) forms the *scalar*
compute price, wage and rent from supply against demand in
slack and binding regimes, with `q` and positive unit cost
supplied. This stage does the complementary half: it derives
the *vector* `q` itself (Stage 1120 network prices fed into
Stage 1174 joint clearing) and proves `unit_cost_pos`, the
positivity hypothesis 1320 supplies. No 1320 theorem is
restated, the draft is not imported, and the binding regime at
derived `q` remains 1320's to compose once integration order
is set. `γ` throughout is the Stage 1167 compute exponent; no
CRRA curvature or issuance parameter appears.

## What is proved

- `VectorPriceClearing`: `q` satisfies the Stage 1120 price
  equations at return `π` and network wage `wnet`, the basket
  costs one at `q`, and Stage 1174 `JointClearing` holds at
  the same `q`. Each field own line, own type.
- `input_price_lower_bound` / `input_price_pos`: `wnet * l j ≤
  q j`; input prices (energy included) are strictly positive
  wherever direct labour is embodied and `wnet > 0`.
- `unit_cost_decomposition`: `unitCost q a = (1 + π) * ∑ j,
  vecMul q Anet j * a j + wnet * ∑ j, l j * a j`.
- `unit_cost_pos`, `unit_cost_lower_bound`,
  `unit_cost_mono_requirements`, `unit_cost_mono_prices`:
  derived unit cost is positive when a used input embodies
  labour, covers the direct labour bill, and is monotone in
  requirements and in input prices.
- `wage_net_pos`, `wage_net_eq_inv_basket_value`,
  `relative_price_cross`, `input_price_eq_at_patience`: the
  network wage is positive and equals the reciprocal of the
  basket's labour value; prices are wage times labour values,
  so relative prices equal relative labour values; at
  `π = 1 / β - 1` the gross markup is exactly `1 / β`.
- `vector_clearing_identities`, `vector_clearing_factor_prices`:
  any clearing carries positive compute price at derived unit
  cost, Euler exhaustion, `Mh = γ * Y`, split = factor incomes,
  `w = wageC`, `r = rentC` with shares `(1 - α - γ) * Y` and
  `α * Y`, positive output and non-negative split.
- `derived_vector_prices` (headline) and
  `DerivedPricePackage` / `derived_package_exists`: from
  primitives — `Anet, l, d, β`, compute primitives,
  requirements `a` — a unique `(wnet, q)` and wage, rent,
  compute price, quantity, split and spending exist clearing
  all three markets at the derived vector, `π = 1 / β - 1`,
  compute price = derived unit cost (slack leg), joined at one
  package for downstream composition. Spending is constructed
  at `γ * Y`, not supplied as 1174's `hMh` was.

## NEGATIVE

- `negative_no_labour_no_price`: no direct labour anywhere ⇒
  the only price vector is zero and unit cost collapses.
- `negative_no_clearing_without_labour`: hence no
  `VectorPriceClearing` exists at all without embodied
  labour; the basket cannot cost one.
- `negative_numeraire_scaling`: doubling the basket halves
  `wnet` and every input price at unchanged technology.
- `negative_wage_consistency_not_numeraire_invariant`: if
  `wnet` equals a fixed wage `W` at basket `d` it cannot also
  equal `W` at the doubled basket. `wnet = wageC` is a pin on
  the basket scale, still open, not claimed.

## Non-vacuity witness

`witness_derived_prices` and `witness_derived_package`: two
goods, `Anet ≡ 1/8`, `l ≡ d ≡ a ≡ 1`, `β = 1/2` (`π = 1`),
`A = 2`, `α = 1/4`, `γ = 1/2`, `K = L = 1`. Derived
`wnet = 1/4`, `q ≡ 1/2`, unit cost and compute price `1`,
positive quantity, wage and rent, in both existential and
package form. Productivity and positive basket labour value
are proved at these values, not assumed.

## Supplied vs derived

| Supplied | Derived |
|---|---|
| Network technology `Anet`, labour requirements `l` | Return `π = 1/β - 1`, gross markup `1/β` |
| Numeraire basket `d`, patience `β` | Network wage `wnet` (closed form, positive) |
| Productivity of `M (1/β - 1) Anet` | Whole input price vector `q` and uniqueness |
| Positive basket labour value (hypothesis on labour-value prices) | Relative prices = relative labour values |
| Compute primitives `A, α, γ`, factor quantities `K, L` | Unit cost: decomposition, positivity, bounds, monotonicity |
| Fixed-proportion requirements `a`, some used input embodying labour | Slack compute price, factor wage/rent and shares, quantity, split, spending, one package |

Constructed, not chosen: the split and spending level (at
`γ * Y`). Not derived: `wnet = wageC` wage consistency,
binding-capacity regime at derived `q` (1320 draft), operator
capacities, heterogeneous operator costs, input substitution,
chosen labour, rent distribution, dynamics, basket choice.

## Imports and composes

Imports (all landed, no draft import, so no draft CI risk):
1120 `NetworkPrices`, 1174 `JointGoodsLabourComputeClearing`,
1136 `JointComputeFactorChoice`, 1167
`ComputeAugmentedProduction`, 1169 `FirmOptimalComputeDemand`.
Cites: 1120 (`network_prices`, `labour_values`, `prices_scale`,
`prices_unique`, `Prices`, `M`), 1174 (`JointClearing`,
`joint_clearing_consistent`, `existence_conditional`), 1136
(`unitCost`), 1167 (`Y`, `wageC`, `rentC`, `prices_pos`,
`factor_shares`, `output_pos`), 1169 (`Cstar`, `cstar_pos`),
`SelfReproduction.vecMul` / `Productive` / `mulVec` through
1120. Every cited name and signature was grep-verified in
`~/workspace/lean-work/formal/`; section-implicit citations are
named (`(κ := G)` for 1174, `(A := Anet)` with `π, w, l, p, p₁`
named for 1120). 1247/1255 and the 1320 draft are prose only.

## Limits, open items and risks

- Wage consistency `wnet = wageC` is the named remaining gap:
  by the scaling NEGATIVE it selects the basket scale given
  the clearing quantity, a fixed point not yet formalised.
  Until then the network wage and factor wage are two derived
  wages in one economy, honestly labelled.
- Slack leg only here; binding regime at derived `q` is 1320's
  once integrated (feed it this `q` and `unit_cost_pos`).
- Fixed proportions `a`; no substitution between inputs, so
  relative input prices do not move quantities within the date.
- One date; no dynamics, no chosen labour or basket.
- Not compiled; no local Lean toolchain, CI compiles the integrated library. Main fix-forward spots: definitional unfolding of
  `vecMul` in `show` steps; `Finset.sum_pos'` argument form;
  anonymous-constructor flattening in the headline and package
  `refine`s and the `∃!` destructuring of `network_prices`;
  `field_simp` normal form in `wage_net_eq_inv_basket_value`;
  `Fin.sum_univ_two` simp forms in the witness proofs before
  `linarith`; `norm_num [...]` closing witness productivity
  and price-equation goals; dot-notation projections through
  `joint_clearing.goods`.

## Priority 1 and 3 audit

`derived_package_exists_witness` now applies `derived_package_exists` at the two goods numbers. Productivity and basket value are proved there. The existing NEGATIVE results drop labour or change the numeraire in the same model.

## Backfill audit (2026-12-21)

Label PARTIAL, aligned with the formal header; not upgraded. Pair already
present, so no Lean change: `witness_derived_prices` applies
`derived_vector_prices` by name and `derived_package_exists_witness`
applies `derived_package_exists` by name at the two-goods numbers, and
the four `negative_*` theorems are same-model NEGATIVEs (no labour /
numeraire scaling). Count verified: 941 lines, 25 declarations,
25 qualified `#print axioms` lines. Not compiled in this round.
Stale header compiled claim flagged and corrected above: the old
header's "compiled in the library" contradicted the limits section's
"Not compiled"; no compile verdict is claimed here.
