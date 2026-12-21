# Stage 1168 — Net output after compute costs

Module: `formal/NetOutputAfterComputeCosts.lean`
Namespace: `NetOutputAfterComputeCosts`
Status: **PARTIAL** (aligned to the formal header; no upgrade).
Backfill witness/NEGATIVE below are not compiled and no CI verdict
is in evidence for them.

## Question

Stage 1147 carried compute's resource cost `(1 - λ) M_t` explicitly not
deducted from goods output. Stage 1167 made compute productive, so gross
output must now pay for the real resources compute uses (Stages
1136/1137 inputs). How is that cost deducted exactly once, and how do
the spending-side and input-side forms of the deduction relate?

## Model

Net output defined once, spending-side: `Ynet A α γ K L C rc =
Y A α γ K L C - rc`, with `rc` instantiated to Stage 1147's
`resourceCost` in dated theorems. Input-side form
`inputDiversion w a C = ∑ k, w k * (a k * C)` prices diverted physical
inputs. Goods price normalised to one, stated not derived.

Supplied: `A α γ`, `K L C`, `λ`, `q`, input prices `w`, requirements
`a`, taste share `θ`. Derived: net output, deduction equivalence,
positivity conditions, spending decomposition.

## Results (15 audited declarations)

- `net_eq_gross_sub_resource`: `Ynet + rc = Y`.
- `net_accounting_closes`: `Ynet + M_t = Y + q * I_t` via Stage 1147
  `spending_split`.
- `inputDiversion_eq`: priced diversion is `unitCost w a * C`.
- `diversion_eq_spending`: at Stage 1137's allocation, priced aggregate
  input use is exactly the funding spending (`inputs_clear`), so the
  two deduction forms agree when the resource share funds the input bill.
- `operator_input_bill`: operator input bill equals revenue at unit-cost
  price; profit zero (`zero_profits`). No rent leg in the deduction.
- `no_double_deduction`: deducting both forms understates net output by
  exactly `rc` (strict when `rc > 0`) — goods-side analogue of Stage
  1148 `no_double_count`, Stage 1149 `reserve_double_count`.
- `net_pos_iff`: `0 < Ynet ↔ rc < Y`.
- `resource_share_iff`: `rc ≤ γ * Y ↔ unitCost w a ≤ rC` when
  `rc = unitCost w a * C` — Stage 1136 unit cost against Stage 1167
  marginal product.
- `net_pos_of_unitCost_le_rC`: unit cost at most marginal product and
  `γ < 1` give positive net output.
- `net_at_euler`: `Ynet = rentC * K + wageC * L + (rC * C - rc)`; if
  `rc` absorbs compute's Euler share, net output is rent plus wage bills.
- `derived_demand_setup`: productive expenditure `γ * Y = rC * C`
  (accounting here, optimality Stage 1169); total spending decomposes
  into Stage 1146 taste spending `θ * (1 - α * β) * Yp t` plus `γ * Y`.
  Clearing the sum against supply is Stage 1171.
- `resourceCost_pos`: resource cost positive when `λ < 1` and taste
  spending positive.
- `gross_output_overstates` (NEGATIVE): gross exceeds net by exactly
  `rc > 0`; a budget against gross `Y` overstates consumable output by
  exactly the resource cost, so Stage 1146's consumption path is
  infeasible as stated once compute is productive and resource-using.
- `witness1168_net_pos_of_unitCost_le_rC` — concrete witness
  (`A = K = L = C = 1`, `α = γ = 1/4`, one input price `1`,
  requirement `1/4`, resource cost `1/4`) applying
  `net_pos_of_unitCost_le_rC` by name.
- `negative1168_dropping_hc` (NEGATIVE) — dropping named hypothesis
  `hc` (`unitCost w a ≤ rC A α γ K L C`): unit cost and resource
  cost `2` against marginal product `1/4`, net output `-1`.

## Built on

Stage 1167 (`Y`, `rentC`, `wageC`, `rC`, `factor_shares`,
`euler_augmented`, `output_pos`), Stage 1147 (`resourceCost`, `inv`,
`spending_split`), Stage 1146 (`M`, `spending_derived`, `spending_pos`),
Stage 1136 (`unitCost`, `profit`), Stage 1137 (`out`, `inputs_clear`,
`zero_profits`). Stage 1147's split was spending-side; new content is
the goods-side deduction and equivalence of the two forms.

## Not claimed

Any equilibrium: no firm chooses `C` yet (Stage 1169), demand sources
not cleared against supply (Stage 1171), prices/shares/`λ` supplied,
goods-price normalisation assumed, `λ` not priced inside the economy.
Any number about a real economy.
