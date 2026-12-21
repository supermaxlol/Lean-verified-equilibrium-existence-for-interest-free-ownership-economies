# Stage 1014: IntegratedFinite (finite-horizon equilibrium of the integrated economy)

File: [`formal/IntegratedFinite.lean`](../../formal/IntegratedFinite.lean) (22 audited declarations; imports Mathlib, `IntegratedIssuance`, `HouseholdPlan`, `LabourTransition`). Result: **PARTIAL** (label as in the formal header). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Household types `i` have mass `μ_i ≥ 0`, leisure weight `φ_i > 0`, non-labour income `m_i ≥ 0`
used in the hours decision, and a saving fraction `κ_i > 0` that drives the ownership shares.
One type `i0` has `m_{i0} = 0` and `μ_{i0} > 0` (Stage 1006's standing assumptions,
`LabourCorners.Hyp`). Output is `A K^α L^(1-α)`, depreciation `0 < δ < 1`, aggregate saving is
the constant share `s > 0` of output (Stage 1008), and a fraction `λ ∈ [0, 1]` of new units is
sold pro rata.

**Equilibrium over `T` dates** (`FiniteEq`). Sequences `K, L, w, r, γ` and hours `ℓ_t i` and
shares `x_t` such that, at every date `t ≤ T`,

* every household's hours meet its hours condition at the wage `w_t` (Stage 1011's `Intra`:
  `w (1 - ℓ) ≤ φ c`, with equality when `ℓ > 0`, where `c = m + w ℓ`),
* labour clears, `L_t = Σ μ_i ℓ_{t,i}`,
* the firm pays marginal products, `w_t = wage(K_t, L_t)`, `r_t = rent(K_t, L_t)`,
* the shares lie on the simplex,

and at every date `t < T`,

* capital accumulates, `K_{t+1} = s Y_t + (1 - δ) K_t`,
* the issuance rate finances investment at the unit price, `γ_t = issueRate δ K_t I_t` with
  `I_t = K_{t+1} - (1 - δ) K_t` (Stage 1012),
* shares follow the many-saver map, `x_{t+1} = stepK γ_t λ κ x_t` (Stage 1013).

**Results.**

* `path_eq`: the recursion `K_{t+1} = s Y(K_t, Leq K_t) + (1 - δ) K_t` with `L_t = Leq K_t`
  (Stage 1008), hours `lopt`, prices at marginal products, `γ_t` from investment and shares from
  `sharePath` is an equilibrium for every horizon `T`. So **an equilibrium exists**, by
  construction; no fixed-point theorem is used.
* `L_eq_Leq`, `unique`: every equilibrium with the same `K_0` and `x_0` is that one, date by
  date. So the equilibrium is **unique**.
* `exists_unique`: both together.
* `firm_optimal`: in an equilibrium the firm maximises profit at every date (Stage 1012's
  `demand_iff`), with zero profit (`zero_profit`).
* `goods_clear`, `financed`, `rate_pos`: consumption `(1 - s) Y_t` plus investment is output,
  the units sold at `(1 - δ) K_t` raise exactly `I_t`, and `γ_t > 0`.
* `income_exhaust`: dividends `x_{t,i} r_t K_t` plus wages are output.
* `no_transfer_one`: with `λ = 1`, the date-`t` financing, preceded by the saving step, clears
  at the unit price, moves no value between households, and gives exactly `x_{t+1}` (Stage
  1013's `endogenous_issue`).

Status: **PARTIAL.** Existence and uniqueness are proved for the constant saving share `s` and
given fractions `κ_i`, with the hours decision taking `m_i` as given.

Update (Stages 1106-1107): at the stationary state, `s` is derived from household choice (`s = s*` is the only saving share whose stationary state households keep), and `m_i` is each type's own dividend income. Saving and dividends along the transition remain OPEN, and `κ_i` are not pinned by choice.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_exists_unique`: `exists_unique` applied by name at one household type
  (`μ = 1`, `m = 0`, `φ = 1`, `κ = 1`), `A = 1`, `α = s = δ = lam = 1 / 2`, `K0 = 1`,
  starting shares `x0 = 1`, horizon `T = 2`.
* `exists_unique_NEGATIVE_dropping_hx0`: same model with starting shares doubled (`x0 = 2`),
  dropping the named hypothesis `hx0` (`Simplex x0`); an equilibrium starting there would
  have shares summing to `2` at date `0`, contradicting the simplex field, so existence fails.

## Not claimed

(1) Optimal saving: `s` and `κ_i` are not derived from the households'
intertemporal problems (Stage 1011 gives sufficiency of Euler plus transversality at given
prices, but the fixed point that makes the saving rule consistent with those prices is not
built). (2) The non-labour income in the hours decision is the given `m_i`, not the dividend
`x_{t,i} r_t K_t / μ_i`; with dividends, income depends on `L_t` inside the period and Stage
1006 does not apply. (3) `λ < 1` is not transfer-free (Stage 1013's `grant_transfer`).
