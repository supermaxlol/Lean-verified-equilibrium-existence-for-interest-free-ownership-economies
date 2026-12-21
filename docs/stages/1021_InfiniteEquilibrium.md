# Stage 1021: InfiniteEquilibrium (infinite-horizon dynamic equilibrium with endogenous labour)

File: [`formal/InfiniteEquilibrium.lean`](../../formal/InfiniteEquilibrium.lean) (13 audited declarations; imports Mathlib, `HorizonLimit`; count corrected from 10: the file had 11 `#print axioms` declarations before this backfill). Label: **PARTIAL**, aligned with the formal header. The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Setting of Stages 1014-1016 (constant saving share `s > 0`, `0 < δ < 1`, fractions `κ_i > 0`,
`λ ∈ [0, 1]`, incomes `m_i` given in the hours decision, Stage 1006's `Hyp`).

**Definition** (`InfEq`). Sequences `K, L, w, r, γ`, hours `ℓ` and shares `x` meeting, at every
date `t : ℕ`: the hours condition at `w_t` (Stage 1011), labour clearing, marginal-product
prices, `K_{t+1} = s Y_t + (1 - δ) K_t`, `γ_t` financing investment at the unit price (Stage
1012), the many-saver share map (Stage 1013), and the simplex.

* `iff_finite`: `InfEq` holds exactly when Stage 1014's `FiniteEq … T` holds for every `T`.
* `path_infEq`: Stage 1014's constructed path is an infinite-horizon equilibrium (existence by
  forward recursion).
* `unique`, `exists_unique`: it is the only one with the given `K_0`, `x_0`.
* `labour_eq`, `hours_eq`: labour is endogenous at every date, `L_t = Leq(K_t)` (Stage 1007),
  and hours are `lopt(w_t, m_i, φ_i)`.
* `stationary_infEq`: the Stage 1015 stationary state, repeated, is an infinite-horizon
  equilibrium.
* `converges`: every infinite-horizon equilibrium converges to it (Stage 1016), for `λ < 1`.
* `ramsey_limit`: with `s = s*`, `K_t / L_t → K*_δ` and `β (1 - δ + r_t) → 1`.
* `horizon_limit`: Stage 1020's horizon-`T` equilibria converge to it in the product topology.

Status: **PARTIAL.** Existence, uniqueness and global convergence of the infinite-horizon
equilibrium with endogenous labour are **PROVED** for the constant saving share `s` and given
`κ_i` and `m_i`. Saving is not optimal: the economy whose saving solves the households'
infinite-horizon problems (Euler equations and transversality consistent with the equilibrium
prices) is **OPEN**.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_exists_unique`: `exists_unique` applied by name at one type (`Fin 1`) of mass `2`,
  income `0`, leisure weight `1`, `κ = 1`, `A = 1`, `α = s = δ = lam = 1 / 2`, started at
  `K0 = 1` with shares `x0 = 1`.
* `exists_unique_NEGATIVE_dropping_hx0`: same model and start `K0 = 1` with claimed starting
  shares `x0 = 2`, dropping the named hypothesis `hx0` (`Simplex x0`); the existence part
  fails, since an equilibrium's date-`0` shares lie on the simplex.

## Not claimed

Optimality of household consumption over the infinite horizon; transversality; dividend income
in the hours decision; uniqueness of the stationary split with `λ = 1` (it fails, Stage 1023).

Update (Stage 1117): the constant saving share used here agrees with log owners' choice only at the stationary capital-output ratio when `δ < 1` (NEGATIVE). Stage 1117 gives the owner-chosen path instead.
