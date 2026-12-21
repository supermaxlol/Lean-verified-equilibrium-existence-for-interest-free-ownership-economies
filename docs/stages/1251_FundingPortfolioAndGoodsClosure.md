# Stage 1251 — Funding, portfolio and goods closure

**Label: PARTIAL.** Integrated in v2.31, compiled in the library; CI compiles the integrated library. Manifest, lakefile and axiom-log entries follow CI
confirmation.

## Objective

Funding, portfolio, goods identity and investment quantities by
construction; retained/distribution bounds from a budget-surplus
interface. Closes the attainable funding/goods legs of Stage
1244's `DateConsistency`, given Stage 1249's saving/expenditure
and Stage 1250's slack price.

## Order of determination

One absorber only, recorded in the module header: saving (1249)
plus retained (budget interface, generated in 1252) gives funds;
the portfolio split `alloc` is a Stage 1240 best response; goods
investment is `alloc`, compute cash the residual. The goods
identity pins the required split; attainability is then an exact
corner-or-equalisation condition. If it fails, the absorber must
move (distribution, retained, price regime, expenditure target)
— stated, not solved by fiat.

## Declarations (14)

Definitions: `fundsOf`, `invCOf`, `allocRequired` (scalar forms
of the design's `par`-indexed definitions; `resource` is passed
explicitly so Stage 1171's `resourceCostOf` enters through the
slack-price hypothesis `resource = γ * Y`).

Theorems:

- `funding_by_construction` — Stage 1173 `Funding` assembled,
  `ph * invCOf = funds - alloc`, non-negativity, no external
  funds cited.
- `goods_identity_iff_alloc_required` — goods identity iff
  `alloc = allocRequired`; at slack price required split is
  `(1 - γ / θ) * Y`; pure goods gap Walras value is itself
  (Stage 1243 `walrasValue`).
- `theta_lt_gamma_no_closure` (NEGATIVE) — `θ < γ`, `Y > 0`
  forces required split negative; no portfolio selection closes
  goods at slack price. Sign condition `γ ≤ θ` named.
- `alloc_attainable_iff` — required split optimal iff feasible
  and corner matches return direction or returns equalise;
  interior forces `Rg = Rc`, corners force the inequalities.
- `fundable_interval` — successor bounds (goods cap, compute
  cash cap, replacement floor) feasible for some split iff an
  explicit interval is non-empty; condition for Stage 1254.
- `retained_distribution_split` — distribution meeting spending
  plus retained meeting fundable minimum fit surplus after
  reserve top-up iff one surplus bound holds.
- `equalisation_not_persistent` (NEGATIVE) — exhibited returns:
  interior split optimal under equalisation, suboptimal under
  either strict gap.
- `closure_regressions` — Stage 1182 `stationary_portfolio` and
  Stage 1209 `funding_split_of_supplied_funds` as special cases.

## Corrections to the design sketch

- The design's attainability phrasing ("corner or equalisation")
  is false as a bare disjunction: a corner split at all funds
  with `Rg < Rc` and positive funds is not optimal. The landed
  form requires the corner to match the return direction
  (`req = 0 ∧ Rg ≤ Rc`, or `req = funds ∧ Rc ≤ Rg`, or
  `Rg = Rc`), with the zero-funds degeneracy handled explicitly.
- Definitions take scalars rather than `par`: the stage's content
  is the closure algebra, and `par`-indexing is Stage 1255's
  assembly. `allocRequired` takes `resource` explicitly.
- Surplus/retained are interface parameters (labelled); the
  dated budget generating them is Stage 1252, per design.

## Supplied / derived

Supplied: saving, retained, surplus, returns, prices, domain
interval conditions. Derived: funding identity, investment
quantities, goods-closure equation and its sign condition,
attainability condition, fundable interval, split bound.

## Not claimed

Return equalisation in equilibrium; simultaneous attainability
of distribution and retained targets when the surplus bound
fails; heterogeneous supply; preservation of domain conditions
(Stage 1254); any number about a real economy.

## Risks for CI

`field_simp` closings in `funding_by_construction` and the
slack-price required-split computation; `le_div_iff₀` plus
`linarith` product-atom matching in `fundable_interval`;
anonymous-constructor flattening of `portfolioBR` membership and
`Funding`; the 16-component destructuring of
`funding_split_of_supplied_funds` in regressions; unused-import lint if
any import resolves only transitively (all cited by qualified
name). Citations verified by grep against `formal/`.

## Priority 1 and 3 fix

Witnesses added. `funding_by_construction_witness` applies the funding headline at concrete numbers. `fundable_interval_witness` applies the interval headline at concrete numbers. Status remains PARTIAL.

## Stricter audit fix

`funding_by_construction_witness` already applied the headline by name. `funding_hsav_necessary` drops only `hsav`: saving is minus one, retained one, allocation zero at zero funds, the other hypotheses hold, and `Funding` fails. Corrected count: 14 axiom-printed declarations (11 theorems), superseding the earlier 11. Not compiled in this round; CI is the verdict. Status remains PARTIAL.
