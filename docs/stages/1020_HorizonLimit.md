# Stage 1020: HorizonLimit (finite horizons converge at equilibrium prices)

File: [`formal/HorizonLimit.lean`](../../formal/HorizonLimit.lean) (20 audited declarations; imports Mathlib, `IntegratedStability`). Label: **PARTIAL** retained (see label mismatch flagged below). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Setting of Stages 1014-1016: constant saving share `s > 0`, `0 < δ < 1`, given fractions
`κ_i > 0`, incomes `m_i` held fixed in the hours decision, a fraction `λ` of new units sold pro
rata. For each horizon `T`, `(K^T, L^T, w^T, r^T, γ^T, ℓ^T, x^T)` is a Stage 1014 equilibrium over
dates `0, …, T` (`FiniteEq … T`), all with the same start `K_0`, `x_0`; prices are
`p^T = (w^T, r^T, γ^T)`.

**Consistency across horizons.** Stage 1014 builds the equilibrium by forward recursion, so the
horizon never enters the construction.

* `restrict`: an equilibrium over `T` is one over every `T' ≤ T`.
* `congr`: only the dates `t ≤ T` (and `t < T` for `γ`) matter.
* `consistent`: two equilibria with the same start, over horizons `T` and `T'`, agree at every
  date `t ≤ min T T'` (issuance rates at `t < min T T'`).
* `eventually_eq`, `eventually_gamma`: for `T ≥ t` (resp. `T > t`) the date-`t` values of the
  horizon-`T` equilibrium are Stage 1014's constructed path at `t`.

**Convergence as `T → ∞`.** **Topology: the product (pointwise) topology** on `ℕ → ℝ` and
`ℕ → I → ℝ` (Mathlib's `Pi` topology, `tendsto_pi_nhds`).

* `tendsto_K`, `tendsto_L`, `tendsto_w`, `tendsto_r`, `tendsto_gamma`, `tendsto_hours`,
  `tendsto_shares`, collected in `horizon_limit`: `(p^T, K^T, L^T, ℓ^T, x^T) → (p^∞, K^∞, L^∞, ℓ^∞,
  x^∞)`, the constructed path, which is the infinite-horizon equilibrium of Stage 1021. Every
  coordinate is eventually constant in `T`.

**Then `t → ∞`.** Fix the Stage 1015 stationary state `(K*, L*, w*, r*, γ*, x*)` (needs `λ < 1`).

* `joint_limit`: along any `(T_n, t_n)` with `t_n ≤ T_n` and `t_n → ∞`, `K^{T_n}_{t_n} → K*`,
  `L → L*`, `w → w*`, `r → r*`, shares `→ x*` (Stage 1016's `integrated_converge`).
* `diagonal`: the terminal values `K^T_T, L^T_T, …` tend to the stationary state.
* `iterated_limit`: `lim_t lim_T K^T_t = K*`, and likewise for `L`, `w`, `r`, `γ`, shares.

**Not uniform in `t`.** A horizon-`T` equilibrium says nothing about dates after `T`.

* `not_uniform`: filling capital with `0` after `T` gives a valid horizon-`T` equilibrium for
  every `T`; the family converges in the product topology, yet
  `|K^T_{T+1} - K^∞_{T+1}| ≥ min K_0 K_lo > 0` for every `T`. With Stage 1014's own filling the
  family is constant and convergence is trivially uniform; nothing in between is claimed.

Status: **PARTIAL** (relabelled from PROVED; constant saving share `s`, given `κ_i`, given `m_i`; the `t → ∞` limits need
`λ < 1`).

**Label mismatch flagged:** the formal header says **PROVED** (for the economy of Stages
1014-1016, with `λ < 1` for the `t → ∞` limits); this note retains **PARTIAL**, not upgraded.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_horizon_limit`: `horizon_limit` applied by name at one type (`Fin 1`) of mass `2`,
  income `0`, leisure weight `1`, `κ = 1`, `A = 1`, `α = s = δ = lam = 1 / 2`, every horizon's
  equilibrium the constant stationary path `K = L = 1`, `w = r = 1 / 2`, `γ = 1`, hours `1 / 2`,
  shares `1`, started at `K0 = 1`, `x0 = 1`.
* `horizon_limit_NEGATIVE_dropping_hK0`: same constant stationary family with claimed starting
  capital `K0 = 2`, dropping the named hypothesis `hK0` (`∀ T, KT T 0 = K0`); the capital
  family is constantly `1` and does not tend to the path started at `2`.

## Not claimed

Convergence of horizon-`T` equilibria in which saving is chosen optimally with a terminal
condition at `T` (then `T` enters the date-`t` choice, as in Stages 886 and 995). Uniform
convergence in `t`. A rate of convergence.
