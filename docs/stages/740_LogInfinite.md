# 740 LogInfinite — 708 with UNBOUNDED log rewards on the infinite horizon (D4/D5 combined, 736's open item)

Status: PROVED

File: [`formal/LogInfinite.lean`](../../formal/LogInfinite.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 1 linter warning, not errors).

Model (708): wealth W ∈ (0, 1], consume κW, save z = (1−κ)W, next wealth z(2−z) (linear price impact). Reward
log(κW), unbounded below. Discount 0 < β < 1.

Method: the substitution v(W) = log W/(1−β) + u(W) (a weighted norm). The log-wealth terms cancel exactly and u solves
a Bellman problem with reward r0(W,κ) = log κ + β/(1−β)(log(1−κ) + log(2−(1−κ)W)), bounded above. Then 736's theorems
(Banach on bounded continuous functions, greedy policy, convergence) are applied to the truncated action set
[ε, 1−ε], and the truncation is shown not to bind:

- (i) `H`: the truncated transformed problem meets 736's hypotheses.
- (ii) `ustar_le`, `ustar_ge`: bounds on u* that do not depend on ε.
- (iii) `eps_exists`, `bell_all`: for small ε, the Bellman inequality holds for every κ ∈ (0,1), not only [ε, 1−ε].
- (iv) `log_telescope`: discounted log utility = transformed rewards + (log W₀ − βⁿ log Wₙ)/(1−β), exactly.
- (v) `plan_optimal`: any plan with κ_t ∈ (0,1) whose discounted log utility converges has value ≤ V(W₀) =
  u*(W₀) + log W₀/(1−β). `greedy_value`: the greedy stationary policy attains V(W₀).

So an optimal stationary consumption policy exists for 708 on the infinite horizon with log rewards and no
truncation. Reused: 736 InfiniteHorizon (all of the contraction/greedy machinery), 708 model, 265's telescoping idea
(log terms cancel against the wealth law).

Not claimed: general unbounded rewards; β = 0 (optimum κ = 1 not attained in (0,1)); random shocks with log (739 +
740 combined is OPEN).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 746: log + finitely many shocks (746); general unbounded rewards OPEN.
- Whatever the list does not cover stays OPEN.
