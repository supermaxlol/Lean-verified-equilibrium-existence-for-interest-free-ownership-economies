# Stage 850 — LogShockUnboundedR (unbounded log rewards on the infinite horizon for every shock bound R ≥ 1)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/LogShockUnboundedR.lean`](../../formal/LogShockUnboundedR.lean) (10 audited declarations; imports LogShock, UndominatedRates). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

In Stage 708's price-impact shock model (`g(W, κ) = z (2 − z)` with saving `z = (1 − κ) W` and shocks `0 < ρ(s) ≤ R`),
Stage 746 proved infinite-horizon optimality for `R ≤ 1`, Stage 766 extended it to `R < 2`, Stage 762 proved that
rates with `(1 − κ) W ≥ 2` yield `g ≤ 0` (ill-posed log utility), and Stage 771 (`UndominatedRates`) proved that
rates with `1 < (1 − κ) W < 2` are dominated by `1 − 1/W` while leaving open (a) how to apply Stage 739's
fixed-action-set Banach theorem to the state-dependent undominated constraint `κ ≥ 1 − 1/W` and (b) monotonicity of
the value function in wealth. This stage resolves both blockers and closes Stage 746 for **every** finite `R ≥ 1`
(including all `R ≥ 2`).

## Proved

- **`HS_R`**: fixed-interval `[0, 1]` reparameterisation `κOf ε W u = (1 − clamp01 u) · max ε (1 − 1/W) + clamp01 u · (1 − ε)`
  for `0 < ε ≤ 1 / (4 R)`, sweeping out `[max ε (1 − 1/W), 1 − ε]` continuously in `(W, u)`, keeping `g(W, κ) ∈ (0, 1]`
  and wealth invariant in `(0, R]`, and attaining the undominated boundary `1 − 1/W` at `u = 0` for every `W > 1`.
- **`bell_undom_all`, `greedy_value_R`**: `ε`-free uniform bounds on the Banach fixed point `u*` yield the Bellman
  inequality for every undominated rate `κ ∈ (0, 1)` with `(1 − κ) W ≤ 1`, and an undominated stationary greedy
  policy attaining `VR(W₀) = u*(W₀) + log W₀ / (1 − β)` for every `W₀ ∈ (0, R]`.
- **`V_strictMono`**: strict monotonicity of `VR` in wealth `W ∈ (0, R]`, proved directly by matching the date-0
  saving `z₁ = (1 − κ₁) W₁` of the greedy policy from `W₁` at any larger wealth `W₂ > W₁`, keeping every
  continuation wealth identical while strictly raising date-0 consumption `W₂ − z₁ > W₁ − z₁`.
- **`bell_V_dominated_lt`, `bell_all_R`, `policy_optimal_all_R`, `optimal_stationary_policy_unbounded_R`**:
  combining `V_strictMono` with `UndominatedRates.dominated` shows every dominated well-posed rate `1 < (1 − κ) W < 2`
  strictly fails the Bellman equation. Hence for every `R ≥ 1` and `0 < β < 1`, there exist a strictly increasing
  value function `V` on `(0, R]` and an undominated stationary optimal policy `τ*` that beats every well-posed
  history-dependent policy (`(1 − κ) W < 2`) on `(0, R]`.

## Not claimed

- Rates with `(1 − κ) W ≥ 2` remain ill-posed (`g ≤ 0`, Stage 762 proved limit).
- Applies to Stage 708's price-impact model with `0 < β < 1` and finitely many positive shocks `0 < ρ(s) ≤ R`.

## Witness and NEGATIVE (backfill)

Neither was present in the formal file and there is no separate `Witness850` module, so both were added.

- **`optimal_stationary_policy_unbounded_R_witness`** applies `optimal_stationary_policy_unbounded_R` by name at shock bound `R = 4`, discount `β = 1 / 2`, and the single certain shock `p = fun _ : Unit => 1`, `ρ = fun _ : Unit => 4`, exporting the full package: a strictly increasing value function on `(0, 4]` and an undominated stationary optimal policy beating every well-posed history-dependent policy.
- **`next_mem_all_NEGATIVE`** keeps the same model (`R = 4`, certain shock `ρ = 4`), dropping the single named hypothesis `hz : (1 - κ) * W < 2` of `next_mem_all` / `bell_all_R` by taking wealth `W = 4` and rate `κ = 1 / 4`, so `(1 - κ) * W = 3`. The other hypotheses still hold (`W ∈ Ioc 0 4`, `κ ∈ Ioo 0 1`), but the next-wealth conclusion fails: `g 4 (1 / 4) = 3 * (2 - 3) = -3`, so `ρ * g 4 (1 / 4) = -12 ∉ Ioc 0 4` (the ill-posed region of Stage 762).
