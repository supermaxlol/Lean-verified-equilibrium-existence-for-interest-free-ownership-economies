# Stage 1009: LabourConverge (convergence to the joint stationary state, and when it fails)

File: [`formal/LabourConverge.lean`](../../formal/LabourConverge.lean) (26 audited declarations; imports Mathlib, `LabourTransition`, `RamseyConverge`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Result: **PARTIAL.** Convergence is proved for the constant-share rule of Stage 1008 with incomes
fixed along the path. The joint stationary state of Stages 974-978 is a rest point, and is
reached from every start, exactly when the share is `s* = α β δ / (1 - β(1-δ))`.

**The transition converges** (`0 < δ ≤ 1`, `s > 0`).

* `fixed_iff`: `K > 0` is a rest point exactly when `K / Leq K = k_s`.
* `exists_fixed`: a rest point exists in `[K_lo, K_hi]` (intermediate value theorem on
  `K / Leq K`).
* `crossing`: capital rises below the rest point and falls above it. The map crosses the
  diagonal once, because `K / Leq K` rises strictly (Stage 1007) and the gap has the sign of
  `s A k^(α-1) - δ`.
* `fixed_unique`: so there is one positive rest point.
* `converge`: from every `K_0 > 0`, `K_t → K_f` and `L_t → Leq K_f`, both monotone (rising from
  below, falling from above). This reuses `RamseyConverge.converge`, `converge_below` and
  `converge_above` (Stage 999) with `g = next`; all their hypotheses are proved here.
* `converge_solow`: the same with the rest point supplied.

**The joint stationary state of Stages 974-978.** Types: one holder `h` (mass 1, leisure
weight `φ_h`) and wage-only workers supplying `L_w = Σ_{i≠h} μ_i/(1+φ_i)` (`HolderEcon`,
`Lsup_holder`). At `k* = K*_δ`: `w* = wage(k*)`, `ρ* = (R(k*) - 1)k*`,
`L* = Lstar(w*, ρ*, φ_h, L_w)` (Stage 965/966), `K* = k* L*`.

* `ks_sstar`: with `s = s*`, `k_s = k*`. `sstar_pos`, `sstar_lt_one`: `0 < s* < 1`.
* `wage_bridge`: the Stage 1005 wage at `(k L, L)` is the Stage 966 wage at `k`.
* `stationary_fixed` (interior, `φ_h ρ* L_w ≤ w*`, Stage 978's condition): with the holder's
  income at its stationary value `ρ* L*`, the 1006 equilibrium at `K*` is `L*`, and `K*` is a
  rest point for `s = s*`.
* `converge_joint`: so from every `K_0 > 0`: `K_t → K*`, `L_t → L*`, `K_t/L_t → k*`, the wage
  tends to `w*`, and the holder's hours tend to its stationary hours `L* - L_w`.
* `corner_fixed`, `converge_corner` (corner, `w* ≤ φ_h ρ* L_w`): with holder income `ρ* L_w`
  the holder does not work, the equilibrium at `k* L_w` is `L_w`, and the path converges to
  `(k* L_w, L_w)`. This solves the corner that Stage 978 left open.

**Failure conditions.**

* `formula_fails_corner`: if `w* < φ_h ρ* L_w`, then `L* < L_w ≤ Leq K` for every `K > 0`. The
  Stage 966 formula is not the equilibrium labour at any capital stock.
* `wrong_saving`, `wrong_saving_stationary`: if `s ≠ s*`, no rest point has intensity `k*`, so
  `K*` is not a rest point and the path converges elsewhere.
* `no_depreciation_diverges`: with `δ = 0`, capital tends to infinity from every start.
* `no_saving_collapses`: with `s = 0`, `0 < δ ≤ 1`, capital tends to zero.

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_converge_solow`: `converge_solow` applied by name at one wage-only type
  (`μ = 1`, `m = 0`, `φ = 1`), `A = 1`, `α = s = δ = 1 / 2`.
* `converge_solow_NEGATIVE_dropping_hs`: same model with `s = 0`, dropping the named
  hypothesis `hs` (`0 < s`); capital next period is `K / 2`, so no positive rest point exists.

## Not claimed (open)

(1) The holder's income moving with the path, `m_t = (rent(K_t, L_t) - δ) K_t`. Income then depends on `L` within the period and can be negative when `rent < δ`, so Stage 1006 does not apply; convergence of that economy is open. The results above freeze the holder's income at its stationary value, which is consistent only at the rest point. (2) Saving chosen optimally (Ramsey with chosen labour); Stage 999 is already partial for fixed labour. (3) Any case where no type has zero income.
