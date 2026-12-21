# Stage 1175: Stationary productive-compute path

Module: `formal/StationaryProductiveComputePath.lean`
Namespace: `StationaryProductiveComputePath`
Status: **PARTIAL**

Stage 1174 cleared goods, labour and compute at one date conditional on
household compute spending agreeing with derived firm demand
(`Mh = γ * Y`). This stage closes that equation across dates: a
positive stationary state at which joint clearing holds, goods capital
is reproduced by the Stage 1130 saving rule applied to output net of
compute's resource cost, and compute capital is reproduced by
replacement investment. Production is Stage 1167's Cobb–Douglas form
at `L = 1`, chosen over a general `F` so the stationary state is
explicit like Stage 1131's `Ks` rather than a fixed-point existence
statement; general `F` is deferred (Stage 1244 territory). This is the
design's recorded decision point, resolved for Cobb–Douglas.

**Convention, fixed here once.** Stationary household compute spending
is compute's Euler share `γ * Ys` and is exactly the resource bill:
price equals unit cost `uc`, `uc * Cs = γ * Ys` (Stage 1171
`resource_cost_identity_of_supplied_prices`). Hardware replacement is funded separately from
saving and retained cash (Stage 1173) at cash cost `ph * I*`, with
Stage 1147's hardware-share rule retained as `I* = lam * (γ * Ys) / ph`
and reproducing stock `Kcs = I* / (δw + δr + δo)`. Goods investment is
`KsC = α * β * (1 - γ) * Ys`: saving share `α * β` applied to output
net of the resource bill, full depreciation.

**Supplied:** `A`, `α`, `γ`, `β`, unit cost `uc` (input prices `q`,
requirements `a` behind it), hardware price `ph`, share `lam`, outflow
rates `δw, δr, δo`. **Derived:** `KsC`, `Cs`, `Ys`, `Kcs`,
consumption, and all identities.

## Results

- `Cs_pow`, `stationary_equations`: closed form
  `Cs = (γ * A * ratio ^ α / uc) ^ (1 / (1 - α - γ))`,
  `ratio = α * β * (1 - γ) * uc / γ`, `KsC = ratio * Cs` satisfies
  `uc * Cs = γ * Ys`, `KsC = α * β * (1 - γ) * Ys`, and
  `Cs = Cstar uc`: Stage 1174's spending-consistency hypothesis is
  discharged, not assumed.
- `stationary_exists_pos` (headline): positive stationary triple in
  the region `α + γ < 1` by explicit construction; no fixed-point
  machinery.
- `stationary_clearing`: Stage 1174 `JointClearing` at the stationary
  state, consumption `(1 - γ) * Ys - KsC ≥ 0` (needs `α * β < 1`),
  goods investment `KsC`; the constant path clears every date.
- `stationary_unique`: any positive `(K, C)` satisfying the two
  stationary equations equals `(KsC, Cs)`. Aggregates pinned;
  ownership/operator splits free.
- `compute_reproduction`: Stage 1150 required replacement at `Kcs` is
  exactly `I*`, shortfall zero, constant stock path preserved.
- `reproduction_exact`: under Stage 1173 funding, goods plus compute
  investment equals saving plus retained cash (no external term), and
  consumption plus goods investment is net output (Stage 1171).
- `legs_converge`: inherited legs converge: goods capital under Stage
  1131's law to `Ks`, compute capital under Stage 1147's transition to
  investment over outflow, cited by name with named arguments.
  Coupled transition convergence is **not** claimed (Stage 1185).
- `zero_gamma_recovers`: at `γ = 0` the stationary equation is Stage
  1131's and `K = Ks`. Boundary is `γ = 0`, not `C = 0` (Stage 1167
  essentiality); the closed form degenerates there, so the regression
  is at equation level.
- `stationary_not_free` (NEGATIVE): replacement bill above saving plus
  retained cash net of goods investment is not fundable (Stage 1173
  `replacement_funded_iff`).
- `wage_share_boundary` (NEGATIVE): `α + γ ≥ 1` gives non-positive
  wage share and wage at any positive state (Stage 1167
  `factor_shares`).
- `stationary_exists_pos_witness`: headline applied by name at
  `A = 4, α = 1/2, β = 2/3, γ = 1/4, uc = 1`.
- `stationary_exists_pos_negative_gamma_zero` (NEGATIVE): dropping
  `hγ : 0 < γ` to `γ = 0` (other headline hypotheses retained) forces
  `C = 0` from the compute-bill equation, so no positive stationary
  triple exists.

## Built on

Stage 1174 (`JointClearing`), Stage 1171 (`ResourceFeasible`,
`netOutput`, `resource_identity`), Stage 1167 (`Y`, `wageC`, `rentC`,
`factor_shares`, `recovers_factor_prices`), Stage 1169 (`Cstar`,
`cstar_pow`, `cstar_pos`), Stage 1173 (`Funding`, `Fundable`,
`replacement_funded_iff`), Stage 1150 (`required`, `shortfall`),
Stage 1147 (`Kc`, `δc`, `kc_converges`), Stage 1131 (`Ks`,
`stationary_iff`, `converges`), Stage 1136 (`unitCost`).

## Status and limits

PARTIAL: existence, uniqueness, clearing, reproduction and funding of
stationary aggregates are proved in Cobb–Douglas form, but log
utility, full depreciation, fixed labour and common patience are
inherited; the saving rule is applied to net output by the stated
convention rather than derived from a joint household problem with
productive compute; coupled transition convergence is not proved.
Partial depreciation and transition stability are Stages 1184–1185;
integrated equilibrium is Stage 1176. Balanced growth not claimed.

Verification: the witness/NEGATIVE pair above was added in a backfill
round that did not compile locally; CI is the verdict for it. The
module carries 13 qualified `#print axioms` lines (11 pre-existing
theorems plus the added pair); manifest and axiom-log entries follow
CI confirmation.
