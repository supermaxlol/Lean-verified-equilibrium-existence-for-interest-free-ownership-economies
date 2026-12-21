# Stage 746 — LogShock: log rewards on the infinite horizon with random shocks

Status: PROVED

File: [`formal/LogShock.lean`](../../formal/LogShock.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 6 linter warnings, not errors).

## Model
This is 708's price-impact model as in 740. Wealth W ∈ (0,1], and the household consumes κW with κ ∈ (0,1). Next wealth is
ρ(s)·g(W,κ), with g = z(2 − z) and z = (1 − κ)W. Shock s occurs with probability p(s), and 0 < ρ(s) ≤ 1. There are finitely many shocks.

## What is proved
- **HS**: the substitution v(W) = log W/(1−β) + u(W) still cancels the log-wealth terms. The shock only adds the
  constant (β/(1−β))·L, where L = Σ p(s) log ρ(s) ≤ 0. The truncated, transformed problem satisfies 739's hypotheses.
- **ustar_le / ustar_ge**: bounds on u* that do not depend on ε.
- **bell_all**: for small enough ε (`eps_exists`, which needs β > 0), the Bellman inequality holds for every κ ∈ (0,1). So the truncation does not bind.
- **JU_le, JL_eq, JL_succ, ET_le_EL**: these cover history-dependent policies τ(shock history, wealth) ∈ (0,1). The expected
  discounted log utility equals the transformed value plus the boundary term (log W₀ − E βⁿ log Wₙ)/(1−β).
- **policy_optimal**: if such a policy's expected discounted log utility converges, its limit is at most
  V(W₀) = u*(W₀) + log W₀/(1−β).
- **greedy_value**: the greedy stationary policy of the truncated problem attains V(W₀). This needs a lower bound ρ_l > 0 on the shocks. With finitely many shocks, that bound is automatic: take the minimum.

## Not claimed
- Shocks with ρ > 1, where wealth can leave (0,1].
- Continuous (non-finite) shock distributions.
- Policies whose log value does not converge. The limsup version is not proved.
- Any model other than 708's.
- A closed form for u*.

## Update 2026-12-02 (stage 762)
Shocks with ρ > 1: 762 `ShockRange` shows that for a shock bound `R < 2` the range `(0, R]` is invariant
(`range_invariant`), and the 740 log split holds there with bounded extra factor (`log_split`, `factor_bounds`). For
`R ≥ 2` the model is ill posed, a NEGATIVE result (`ill_posed`, `reach`). Still OPEN: the full optimality theorem on
`(0, R]` in Lean, and continuous shock distributions.

## Witness / NEGATIVE backfill

`greedy_policy_witness` applies `greedy_value` and `policy_optimal` by name in the one-shock-state model (`p = ρ = 1`, `β = 1/2`, initial wealth `1/2`, `ε` from `eps_exists`): an admissible policy attains a limit `U` and no convergent admissible policy beats `U`. `next_wealth_without_shock_bound_NEGATIVE` drops the named hypothesis `hρ1 : ρ ≤ 1` in the same model (`ρ = 2`, `W = 1`, `κ = 1/4`): next wealth `15/8` leaves `(0, 1]`, so `next_mem`'s conclusion fails. Qualified `#print axioms` lines for both are in the formal file. Note label PROVED already matched the formal header. This backfill was not compiled in this round (no local compile run) and the axiom-audit output is not in evidence here; the compiled status above refers to the pre-existing stage content.
