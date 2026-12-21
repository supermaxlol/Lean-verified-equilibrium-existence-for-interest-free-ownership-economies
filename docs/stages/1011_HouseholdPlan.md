# Stage 1011: HouseholdPlan (household optimisation with depreciation and labour)

File: [`formal/HouseholdPlan.lean`](../../formal/HouseholdPlan.lean) (23 audited declarations; imports Mathlib, `HouseholdState`, `RamseyDecentral`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Result: **PARTIAL.** Sufficiency is proved for the joint hours and saving problem, with and
without the no-borrowing limit. Necessity is proved at finite horizons, for the saving margin.

Setting: given prices, a gross return `R_t = 1 - δ + r_t` (`grossReturn`) and a wage
`w_t > 0`. A plan is holdings `a_t` (with `a_0` given) and hours `ℓ_t ∈ [0, 1)`. Consumption is
`c_t = R_t a_t + w_t ℓ_t - a_{t+1}` (Stage 1002's `hcons` with labour income). Period utility
`log c_t + φ log (1 - ℓ_t)`, `φ > 0`, discount `β > 0`. No borrowing: `a_t ≥ 0`.

* `grossReturn_one`: at `L = 1` the gross return is Stage 922's `rgross`.

**Within the date.** `Intra(w, φ, c, ℓ)` means `w (1 - ℓ) ≤ φ c`, with equality when `ℓ > 0`.

* `lopt_intra`, `intra_lopt`, `intra_iff_lopt`: hours `ℓ ≥ 0` meet `Intra` with
  `c = m + w ℓ` exactly when `ℓ = lopt w m φ` (Stage 1003).
* `intra_plan_iff`: in a plan, where `m_t = R_t a_t - a_{t+1} ≥ 0`, this says
  `ℓ_t = lopt(w_t, m_t, φ)`.
* `state_hours_intra`: the hours of a type in a valid Stage 1010 state meet `Intra`.

**Sufficiency.** A candidate meets `Intra` at every date and the constrained Euler condition
`β R_{t+1} c_t ≤ c_{t+1}`, with equality whenever `a_{t+1} > 0`.

* `period_gap`: at one date the gain of any other plan is at most
  `(R_t (a'_t - a_t) - (a'_{t+1} - a_{t+1})) / c_t`; the hours term drops out by `Intra`.
* `gain_bound`, `le_tail`: summed to `T`, the gain of any no-borrowing plan with the same `a_0`
  is at most `β^T a_{T+1} / c_T`.
* `optimal`: with transversality, the candidate is optimal among no-borrowing plans with
  convergent utility.
* `optimal_unconstrained`: the case where the Euler equation holds with equality everywhere.
* `zero_saving_optimal`: a candidate that never carries holdings forward is optimal at every
  horizon, with no transversality condition.
* `wage_earner_optimal`: constant `R`, `w`, `a_0 = 0`, `β R ≤ 1`: holding nothing and working
  `1 / (1 + φ)` is optimal at every horizon. With `β R < 1` the household would like to borrow
  against its wages, so the limit binds.

**Necessity for the saving margin.**

* `euler_local`: if no reallocation of `ε ≥ -a_{t+1}` from `c_t` to `c_{t+1}` (at the rate
  `R > 0`) raises `log c_t + β log c_{t+1}`, then `β R c_t ≤ c_{t+1}`, with equality when
  `a_{t+1} > 0`. `frac_down` is an algebra step.
* `shift`, `cons_shift_self`, `cons_shift_succ`, `cons_shift_other`, `shift_sum`: such a
  reallocation changes consumption at `t` and `t + 1` only.
* `finite_optimal_euler`: a plan optimal at horizon `T` among no-borrowing plans with the same
  hours meets the constrained Euler condition at every `t` with `t + 1 ≤ T`.

The proofs use only `log x - log y ≤ (x - y) / y`. The sufficiency argument is Stage 1002's
`household_gain_bound` with an hours term and Stage 907's slackness step.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_wage_earner_optimal`: `wage_earner_optimal` applied by name at `β = 1 / 2`, `φ = 1`,
  `R = 1`, `w = 2`, against working `1 / 2` and holding nothing, horizon `T = 0`.
* `wage_earner_optimal_NEGATIVE_dropping_hβR`: same model at `R = 4` (`β R = 2`), dropping the
  named hypothesis `hβR` (`β * R ≤ 1`); carrying `1 / 4` into date 1 (consumption `3 / 4` then
  `2`) strictly beats holding nothing at horizon `T = 1`.

## Not claimed

Existence of a plan meeting the conditions at general prices, beyond the constant-price wage
earner. Necessity of the Euler condition or of transversality in the infinite-horizon problem.
Necessity of `Intra` jointly with saving (it is characterised date by date through `lopt`).
That `R_t` and `w_t` clear markets: they are given here. Utility other than log.
