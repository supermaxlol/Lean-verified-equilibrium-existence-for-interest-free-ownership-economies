# Stage 1025: MainExistence (main dynamic equilibrium existence theorem)

File: [`formal/MainExistence.lean`](../../formal/MainExistence.lean) (12 audited declarations; imports Mathlib, `ProductiveOwnershipEconomy`, `IntegratedWelfare`). Status: **PARTIAL**. The witness batch below awaits the coordinator compile. No new compile verdict is claimed here.

Setting: a valid economy `e` of Stage 1024 (household types with `μ, φ, m, κ`, technology
`A, α`, depreciation `δ`, saving share `s`, sold fraction `λ`, technology growth `g`, start
`(K0, x0)`). Write `n` for the number of household types and `γ* = δ / (1 - δ)`.

This stage proves nothing new. It collects Stages 1014-1022 into one statement about one
object.

**Components.**

* `exists_unique`: from `(K0, x0)` there is exactly one infinite-horizon dynamic equilibrium,
  and it is Stage 1014's constructed path (Stage 1021). Holds for `0 ≤ λ ≤ 1`.
* `stationary`: there is exactly one stationary equilibrium, with issuance rate `γ*`
  (Stage 1015). Needs `λ < 1`.
* `converges`: every infinite-horizon equilibrium, from any start, converges to it in capital,
  labour, the wage, the rent, the issuance rate and every ownership share (Stages 1016, 1021).
  Needs `λ < 1`. This is the global convergence proved in Stage 1016 for this economy; nothing
  beyond it is assumed.
* `derived`: in every equilibrium, labour at each date is the within-period labour equilibrium
  at that date's capital, hours are the optimal hours at the wage, output is the derived output
  `A K^α (Leq K)^(1-α)` of Stage 1018, it is positive, and wages plus rents exhaust it.
* `floor`: in every equilibrium with `λ < 1`, from date one every share is at least
  `(1 - λ) γ_{t-1} / (n (1 + γ_{t-1})) > 0` (Stage 1013), and the stationary shares are at least
  `(1 - λ) δ / n` (Stage 1017).
* `balanced`: with technology `(1 + g)^t`, a balanced growth path exists, with issuance rate
  `(δ + g) / (1 - δ)` and output growing at rate `g`, and every growth equilibrium converges to
  it, with capital growing at the factor `1 + g` in the limit (Stage 1022). Needs `λ < 1`.
* `patient_limit`: if `s = s*` for a discount factor `β`, the limit intensity is the patient
  Ramsey intensity and the limit gross return on ownership is `1/β` (Stage 1021).

**The theorem.** `main` is the conjunction of `exists_unique`, `stationary`, `converges`,
`derived`, `floor` and `balanced`, for a valid economy with `λ < 1`.

Status: **PARTIAL.** Every component is **PROVED** for the economy of Stage 1024. That economy
has a constant saving share `s` and given fractions `κ_i`, and the hours decision uses the given
incomes `m_i`. These are the two places where the theorem is partial.

Update (Stages 1106-1107): at the stationary state, `s` is derived from household choice (`s = s*` is the only saving share whose stationary state households keep), and `m_i` is each type's own dividend income. Saving and dividends along the transition remain OPEN, and `κ_i` are not pinned by choice.

## Not claimed (OPEN)

That `s` and `κ_i` come from the households' intertemporal
problems: the fixed point that makes the saving rule consistent with equilibrium prices is not
built (Stages 1011, 1014, 1021). The hours decision with dividend income. Growth set by saving:
the long-run rate is the given `g` (Stage 1022, NEGATIVE for this technology). For `λ = 1` the
stationary split is not unique and no floor holds (Stages 1016, 1023, NEGATIVE).

Correction (fix brief): 1106/1107 do not derive saving along transition here. Saving/dividends transition OPEN, kappa not pinned.

## Witness and NEGATIVE (fix brief, Priority 1 and 3)

* `main_witness` gives one concrete two-type economy. It has `lam = 1 / 2 < 1`.
  It has distinct saving fractions. One type lives on wages alone. Every `Valid`
  field holds. The full six-component conclusion of `main` holds for it.
* `main_NEGATIVE_hK0` uses the same economy with `K0 = 0`. Every other `Valid`
  field holds. Also `lam < 1` holds. No equilibrium starts at zero capital.
  Component one of `main` fails without `hK0`.
* Labels stay PARTIAL. Saving and dividends along the transition stay OPEN.
  The fractions `kappa` stay supplied.
