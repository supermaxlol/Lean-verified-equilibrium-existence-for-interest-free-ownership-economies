# Stage 851 — UniquenessBoundaries (sharp multi-state step bound, multi-state antitone forward fixed points, and non-CRRA overlap uniqueness)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim, and no label is upgraded)

File: [`formal/UniquenessBoundaries.lean`](../../formal/UniquenessBoundaries.lean) (8 audited declarations; imports StepMultiState, ForwardUnique, LogPlusOverlap). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for the audited declarations, but their audit output is not in evidence.

## Why this stage

Closes three uniqueness boundaries left open in `docs/ROADMAP.md` after Stages 780, 836, and 837:
1. whether Stage 836's multi-state slope bound `Σ_h k_h < 1` is sharp across state distributions;
2. whether Stage 837's one-state antitone forward fixed-point uniqueness extends to several states;
3. uniqueness of Stage 780's non-CRRA overlapping-payoff equilibria (`LogPlusOverlap`).

## Proved

- **Sharpness of Stage 836's multi-state step bound (`multi_state_bound_sharp`)**:
  while Stage 785 proved the sharp one-state bound is `Σ_h k_h / (1 + γ_h) < 1`, across state distributions
  Stage 836's bound `Σ_h k_h < 1` is **sharp** for every `γ > 0`: for every `γ > 0` and every `k > 1` (including
  `1 < k < 1 + γ`, strictly inside the one-state uniqueness region), there exists a two-state economy with slope
  bound `k` and two distinct strictly positive step equilibria `A₁ = 1 < 2 = A₂`.
- **Multi-state antitone forward fixed points (`fixed_unique_anti_multi`, `forward_unique_anti_multi`,
  `anti_multi_not_unique`)**:
  - *Positive:* on any finite state space `S`, every antitone map `Φ` satisfying strict sub-inverse-homogeneity
    `∀ V > 0, ∀ μ ∈ (0, 1), ∀ s, μ · Φ(μ • V) s < Φ V s` has at most one positive fixed point (and hence a unique
    forward-looking equilibrium `(V, p, a)`).
  - *Sharp boundary counterexample:* on `S = Bool`, `Φ(v₁, v₂) = (1/v₂, 1/v₁)` is antitone, satisfies the boundary
    equality `μ · Φ(μ • V) = Φ V`, and admits a continuum `{(t, 1/t) | t > 0}` of strictly positive fixed points.
- **Uniqueness for non-CRRA overlapping-payoff equilibria (`law_of_demand_core`, `rra_le_one_sum_bound`,
  `logplus_overlap_unique`)**:
  for Stage 780's non-homothetic utilities `v_h(w) = log w + g_h(w)`, whenever each household's elasticity
  `w ↦ w · g_h'(w)` is non-decreasing on `(0, ∞)` (equivalently `RRA ≤ 1`, satisfied e.g. by `g_h(w) = β log(1 + w)`):
  1. every household obeys the exact law-of-demand monotonicity `∑_j (u_j − u'_j)(q_j − q'_j) ≤ 0`, with equality
     iff state wealth `W R u s = W R u' s` in every state `s`;
  2. any two Stage 780 equilibria `(q, u)` and `(q', u')` give every household the exact same state-wealth profile
     `W R (u h) = W R (u' h)` and agree on every active issue's price `q j` (and on all prices `q = q'` when `c j = 0`).

## Not claimed

- Uniqueness of `LogPlusOverlap` when `w ↦ w · g_h'(w)` decreases (`RRA > 1`).
- Uniqueness of individual unit holdings across redundant issues (already known to fail by Stage 483).

## Witness and NEGATIVE (backfill)

Concrete NEGATIVEs were already present in the formal file (`multi_state_bound_sharp`, the sharpness counterexample for Stage 836's bound, and `anti_multi_not_unique`, the boundary-equality counterexample dropping the strictness in `hsub` of `fixed_unique_anti_multi`) and there is no separate `Witness851` module, but no concrete witness applying a headline theorem was present, so the missing witness was added. `multi_state_bound_sharp_witness` applies `multi_state_bound_sharp` by name at `γ = 1` and slope bound `k = 3 / 2` (strictly inside the one-state uniqueness region `k < 1 + γ = 2`), exporting the full conclusion: a two-state distribution `π`, income `y > 0`, and positive ratio profile `r` with slope bound `3 / 2` admitting two distinct strictly positive step equilibria `A₁ = 1 < 2 = A₂`.
