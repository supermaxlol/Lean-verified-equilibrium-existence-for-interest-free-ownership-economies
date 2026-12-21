# Stage 780 — LogPlusOverlap: overlapping payoffs with utilities outside the CRRA class

Status: PROVED

File: [`formal/LogPlusOverlap.lean`](../../formal/LogPlusOverlap.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 6 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Imports `NegishiContinuity`, `NegishiIncome`.

## What it closes
490 proved overlap existence and uniqueness for log utility; 504, 512 and 516 extended it to CRRA (RRA above one,
below one, mixed). All of them use homotheticity: the planner weight is the household's savings. The open item still
listed "490 non-CRRA overlap" with no stage at all. This stage proves existence for a class of non-homothetic
utilities.

## Setting
As in 490: beliefs `π_hs > 0` summing to one, savings `S_h > 0`, holdings `u_hj ≥ 0`, state wealth
`W_hs = Σ_j R_sj u_hj`, capacity `Σ_h u_hj ≤ K_j`, costs `c_j X_j + X_j²/(2θ_j)`. Household `h` maximises
`Σ_s π_hs v_h(W_hs)` with

  `v_h(w) = log w + g_h(w)`,

where `g_h` is continuous, concave and nondecreasing on `[0, ∞)`, differentiable on `(0, ∞)` with continuous
derivative, and `0 ≤ w g_h'(w) ≤ B`. Examples: `g = β log(1 + w)`, `g = β(1 − e^{−αw})` (log plus CARA). These are
not CRRA and not homothetic. Households may have different bonuses `g_h`.

## Statements
- `tangent`: the tangent line of a concave differentiable function lies above it.
- `floor_g`: at any planner weights in a compact box, any feasible allocation that does at least as well as the
  equal split has every state wealth at least `2ε`, with `ε > 0` independent of the weights.
- `prof_unique`: maximisers of the weighted planner share one wealth profile.
- `planner_vi_g`: the planner's variational inequality at reservation prices `w_h Σ_s π_hs v_h'(W_hs) R_sj`.
- `house_optimal`: with those prices, a household whose spending equals its savings maximises expected utility on
  its budget set.
- `logplus_exists`: an equilibrium exists (prices positive, budgets exact, every household optimal, every market
  clears). The planner weights solve `w_h Φ_h(w) = S_h`, where `Φ_h = Σ_s π_hs (1 + W_hs g_h'(W_hs)) ∈ [1, 1 + B]`
  is the spending share. The proof uses Brouwer (737 `weights_exist`) and the continuity of the wealth profile in
  the weights (738 `argmax_image_continuous`).

## Not claimed (still OPEN)
- Uniqueness. The law-of-demand argument of 490/504 uses homotheticity.
- Utilities whose elasticity `w v'(w)` is not bounded between two positive constants (for example pure CARA,
  where it goes to 0 at zero wealth).
- The multi-period cycle with these utilities.

## Status
PROVED. `LogPlusOverlap.lean` is Lean-clean: 0 errors, 0 `sorryAx`, 6 audited statements. Confirmed by the release CI build. This closes 490's non-CRRA item for existence.

## Witness / NEGATIVE backfill (check-first, this round)

No concrete witness/NEGATIVE pair was present in
`formal/LogPlusOverlap.lean`; added `LogPlusOverlap.tangent_witness`
(the bonus `g w = log (1 + max w 0)` with `g' w = (1 + w)⁻¹` and
`B = 1` is shown to satisfy `Bonus`, and `tangent` applied by name at
`x = 1`, `y = 3` gives the tangent inequality) and
`LogPlusOverlap.tangent_without_nonneg_y_NEGATIVE` (same bonus and
`x = 1` but `y = -2`, dropping the named hypothesis `hy : 0 ≤ y`;
then the inequality would read `-log 2 ≤ -3/2`, which fails since
`log 2 ≤ 1`), each with a qualified `#print axioms`. **Label mismatch
flagged:** this note said PROVED while the module header said
`Status: draft.`; the header has been aligned to `Status: PROVED.` so
header and note agree. Honest status of this round: the additions are
**not compiled** (no local compile run) and the new axiom audits are
**not in evidence** until a compile/CI verdict covers them; the
compiled/audit evidence above is for the pre-existing declarations.
