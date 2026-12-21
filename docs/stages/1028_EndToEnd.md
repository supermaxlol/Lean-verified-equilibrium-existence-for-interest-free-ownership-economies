# Stage 1028: EndToEnd (end-to-end productive-ownership theorem)

File: [`formal/EndToEnd.lean`](../../formal/EndToEnd.lean) (11 audited declarations; imports Mathlib, `DomainAtlas`). Label: **PARTIAL**, aligned with the formal header. No backfill added in this round: the witness/NEGATIVE pair for `productive_ownership` already exists in `formal/Witness1028.lean` (see below), so no duplicate pair was added in-file; nothing here is newly compiled and there is no new CI verdict in evidence.

Setting: a valid economy `e` of Stage 1024 with `λ < 1` (the domain of Stage 1027). The
primitives are household types with masses `μ_i`, leisure weights `φ_i`, incomes `m_i` used in
the hours decision and saving fractions `κ_i`; technology `A K^α L^(1-α)`; depreciation `δ`;
saving share `s`; sold fraction `λ`; technology growth `g`; start `(K0, x0)`. Write `n` for the
number of household types, `γ* = δ / (1 - δ)` and `k_s = (s A / δ)^(1/(1-α))`.

This stage proves nothing new. It assembles Stages 1025, 1026 and 1027 into one theorem about
one object. Each component is a named proposition about `e`, proved by import.

**Components.**

* `OutputDerived`: in every equilibrium, at every date, labour is the within-period labour
  equilibrium at that date's capital, hours are optimal at the wage, output is the derived output
  `A K^α (Leq K)^(1-α)` of Stage 1018, it is positive, and wages plus rents exhaust it
  (Stage 1025's `derived`).
* `UniqueEquilibrium`: from `(K0, x0)` there is exactly one infinite-horizon equilibrium
  (Stages 1021, 1025).
* `IssuanceFinances`: in every equilibrium, at every date, the unit price
  `p_t = (1 - δ) K_t` is positive, the issuance rate `γ_t` is positive, and `p_t γ_t` equals
  investment; goods clear; dividends `x_{t,i} r_t K_t` plus wages are output; profit is zero
  (Stages 1013, 1014, 1026). No asset other than ownership units exists, so no interest is paid:
  the return on ownership is the rent on capital.
* `StationaryUnique`: exactly one stationary equilibrium, with issuance rate `γ*`, intensity
  `k_s`, and shares strictly ordered by `κ` (Stages 1015, 1017, 1027).
* `GlobalConvergence`: every equilibrium, from any start, converges to it in capital, labour,
  the wage, the rent, the issuance rate and every share (Stage 1016). This is the global
  convergence proved there; nothing beyond it is assumed.
* `ShareFloor`: from date one every share is at least `(1 - λ) γ_{t-1} / (n (1 + γ_{t-1})) > 0`,
  and every stationary share is at least `(1 - λ) δ / n > 0` (Stages 1013, 1017).
* `PatientRamsey`: if `s = s*` for a discount factor `β ∈ (0, 1)`, the stationary intensity is
  the patient Ramsey intensity `K*_δ` and the gross return on ownership `1 - δ + r` is `1/β`;
  every equilibrium path converges to that intensity and that return (Stages 1015, 1021).
* `BalancedGrowth`: with technology `(1 + g)^t` a balanced growth path exists, with issuance rate
  `(δ + g) / (1 - δ)` and output growing at the exogenous rate `g`, and every growth equilibrium
  converges to it (Stage 1022).
* `StationaryPlanner`: with `s = s*`, at the stationary equilibrium a representative household
  at the market prices consumes the planner's consumption and meets its Euler equation, and no
  feasible per-worker path from the stationary intensity beats staying (log utility; Stages 1002,
  1017, 1026).
* `RepresentativePlanner`: for the economy's technology, a competitive equilibrium of the
  one-household ownership economy that meets the Euler equation and transversality is optimal for
  the planner (log utility; Stage 1002's `equilibrium_is_planner`, restated in Stage 1026).

**The theorem.** `productive_ownership` is the conjunction of all ten, for a valid economy with
`λ < 1`.

## Scope

**PROVED** (for the economy of Stage 1024 with `λ < 1`): every component above. Output from
technology and equilibrium labour. Existence and uniqueness of the infinite-horizon equilibrium.
Financing of investment by issuing ownership units at the unit price `(1 - δ) K_t`, with no
interest-bearing claim. A unique stationary equilibrium and global convergence to it. A positive
floor under every share. The patient Ramsey intensity and the return `1/β` when `s = s*`.
Balanced growth at the exogenous rate `g`. Planner optimality of the market outcome in the
representative case. Comparative statics of the stationary state on the domain (Stage 1027).

**PARTIAL.**

* Saving is the constant share `s`, and the fractions `κ_i` and incomes `m_i` are given numbers
  in the integrated economy. The fixed point that makes them the outcome of the households'
  intertemporal problems at equilibrium prices is not built.
* Optimal saving is proved only for a representative household with bounded continuous utility:
  a unique continuous optimal policy for bounded, strictly concave, nondecreasing utility
  (Stages 1020-1021, `InfiniteOptimal.optimal_unique`, `InfiniteOptimal.pol_continuous`). That
  policy is not decentralised into the integrated economy.
* With log utility, planner optimality is proved by sufficiency (Euler equation and
  transversality imply optimality, Stage 1002) and at the stationary state; existence of an
  optimal plan and of a policy function for log utility are **OPEN**.
* The price `(1 - δ) K_t` is the fair, transfer-free clearing price only when every new unit is
  sold (`λ = 1`, Stage 1026's `no_transfer_one`). With `λ < 1` the equal grant of the fraction
  `1 - λ` of new units is a value transfer (Stage 1026's `grant_transfer`), and that transfer pays
  for the floor.
* The welfare results hold in the representative, per-worker economy at `s = s*`, not for the
  many-household equilibrium.

**NEGATIVE.**

* Endogenous growth for this technology: with `α < 1` the long-run growth rate is the given `g`
  whatever `s`, `κ` or `λ` (Stage 1022's `saving_level_not_growth`).
* The transfer-free case `λ = 1` loses the floor and the unique split: the less patient share
  tends to zero, and with two or more types the stationary split is not unique (Stage 1027's
  `lambda_one_no_floor`, `lambda_one_not_unique`, `lambda_one_continuum`).
* `δ = 0`, `δ = 1` and `δ + g ≤ 0` break the stationary state, the financing and balanced growth
  (Stage 1027).

**OPEN.** Optimal saving with endogenous prices in the many-household economy. Dividend income in
the hours decision. Pareto efficiency, or any welfare ranking, of the many-household equilibrium.

**The core scope is frozen here.** Later stages may add results outside this scope, but they do
not change the statement of `productive_ownership`.

Status: **PARTIAL.** Every component is **PROVED** for the economy of Stage 1024. The partial
points are the given saving share, fractions and incomes, as listed above.

Update (Stages 1106-1107): at the stationary state, `s` is derived from household choice (`s = s*` is the only saving share whose stationary state households keep), and `m_i` is each type's own dividend income. Saving and dividends along the transition remain OPEN, and `κ_i` are not pinned by choice.

## Not claimed

That saving, the fractions `κ_i` or the incomes `m_i` are endogenous.
That growth is endogenous. Any result for `λ = 1` beyond the failure cases.

Capstone witness/NEGATIVE pair: `formal/Witness1028.lean`; see `docs/connect-bridges/CAPSTONE_WITNESSES.md`. PARTIAL; counts unchanged 0 / 2 / 10; no label upgraded.

Correction (fix brief): 1106/1107 do not derive saving along transition here. Saving/dividends transition OPEN, kappa not pinned.
