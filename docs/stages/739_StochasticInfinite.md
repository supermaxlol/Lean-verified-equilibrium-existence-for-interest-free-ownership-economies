# 739 StochasticInfinite — infinite horizon with finitely many random shocks (D5 extension, 736's open item)

Status: PARTIAL

File: [`formal/StochasticInfinite.lean`](../../formal/StochasticInfinite.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 4 clean audits, no sorryAx; 1 linter warning, not errors).

736 proved the infinite-horizon Bellman results for deterministic transitions. 739 repeats them with a finite shock
set: next state f(x, a, s) with probabilities p(s) ≥ 0, Σ_s p(s) = 1. Reused: 736's construction (bounded continuous
functions X →ᵇ ℝ, Banach fixed point, compact action set, continuous reward and transitions); 730's finite-shock
expectation. Results:

- Bellman operator T v(x) = sup_{a∈A} r(x,a) + β Σ_s p(s) v(f(x,a,s)) is a β-contraction (`T_contr`); unique fixed
  point v* (`vstar_unique`), Bellman equation (`bell`).
- A stationary greedy policy σ exists (`greedy`).
- Any Markov policy (actions may depend on time and state) has n-period value ≤ v*(x) + βⁿ‖v*‖ (`policy_le`).
- The greedy policy's n-period value is within βⁿ‖v*‖ of v* (`greedy_close`) and converges to v* (`greedy_tendsto`).

Not claimed: history-dependent policies, infinitely many shocks, unbounded rewards (for 708's log rewards see 740).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 744, 746: history-dependent policies (744); log rewards with finitely many shocks (746).
- Infinitely many shocks and general unbounded rewards stay OPEN.
