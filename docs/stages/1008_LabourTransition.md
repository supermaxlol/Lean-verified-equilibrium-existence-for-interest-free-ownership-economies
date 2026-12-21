# Stage 1008: LabourTransition (the transition with labour chosen in every period)

File: [`formal/LabourTransition.lean`](../../formal/LabourTransition.lean) (29 audited declarations; imports Mathlib, `LabourCorners`, `LabourCapitalCRS`). Not compiled in this backfill round; no CI verdict in evidence.

Result: **PROVED** for a constant saving share with incomes held fixed along the path.

Each period capital `K_t > 0` is given, labour is the within-period equilibrium
`L_t = Leq K_t` of Stages 1006-1007, and a share `s` of output is saved:

  `K_{t+1} = s · A K_t^α L_t^(1-α) + (1 - δ) K_t`,  `L_{t+1} = Leq K_{t+1}`.

**Which saving rule.** Stages 974-978 define their stationary state by the patient holder's
Euler condition `β R(k) = 1` and give no rule for saving off the stationary state, so there is
no rule there to match. This stage uses the constant-share rule; Stage 1009 shows which share
reproduces the 974-978 state.

Notation: `Λ = Σ μ_i`, `ℓ₀ = μ_{i0}/(1+φ_{i0})`, `k_s = (s A / δ)^(1/(1-α))`, `K_lo = k_s ℓ₀`,
`K_hi = k_s Λ`.

* `step`, `step_path`: the joint map `(K_t, L_t) ↦ (K_{t+1}, L_{t+1})`, and the path follows it.
  The map depends on `L_t` only through `K_t`.
* `next_pos`: `K_{t+1} > 0` when `K_t > 0` (`s > 0`, `δ ≤ 1`).
* `next_mono`, `next_continuousOn`: `K_{t+1}` is nondecreasing and continuous in `K_t` on
  `(0, ∞)` (uses `Leq_mono` and `Leq_continuousOn` of Stage 1007).
* `ks_identity`: `s A k_s^α = δ k_s`.
* `gap`: with `k = K / L`, `K_{t+1} - K_t = L k (s A k^(α-1) - δ)`; `psi_*` give the sign of the
  bracket (positive below `k_s`, zero at `k_s`, negative above).
* `up_below`, `down_above`: capital does not fall when `K_t ≤ K_lo` and does not rise when
  `K_t ≥ K_hi`.
* `invariant`: `[K_lo, K_hi]` maps into itself.
* `path_bounds`: from any `K_0 > 0`, every `K_t` lies in `[min K_0 K_lo, max K_0 K_hi]` and every
  `L_t` in `[ℓ₀, Λ]`. So the path is well defined, positive and bounded, and labour stays away
  from zero.

## Not claimed

A saving rule derived from optimisation (Ramsey with chosen labour). Incomes that move with `K_t` or `L_t` along the path, such as the holder income `(rent - δ) K_t` of Stage 975.

## Backfill audit

Witness: `path_bounds_witness` applies `path_bounds` by name with one
type (`Fin 1`) of mass `1`, non-labour income `0`, leisure weight
`1`, at `A = 2`, `α = 1 / 2`, `s = 1 / 2`, `δ = 1 / 2`, `K₀ = 1`,
`t = 1`. NEGATIVE: `path_bounds_NEGATIVE` drops the single named
hypothesis `hδ1` (`δ ≤ 1`) in the same model with `δ = 10` instead;
equilibrium labour at `K = 1` is `1 / 2` and output there is at most
`2`, so next capital is negative and the positivity part of the
conclusion fails without `hδ1` (`Hyp`, `hs`, `hδ`, `h₀` still hold).
Label: PROVED, aligned with the formal header's "Status: PROVED for
the constant-share saving rule with fixed incomes", not upgraded.
Not compiled in this backfill round; no CI verdict in evidence.
