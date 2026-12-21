# Stage 1020 supplement: HorizonOptimal (Bellman contraction, value function, finite horizons converge)

File: [`formal/HorizonOptimal.lean`](../../formal/HorizonOptimal.lean) (24 audited declarations; imports Mathlib, `RamseyBounded`). Label: **PROVED**, aligned with the formal header. The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Parts adapted from LeanEconomics (https://github.com/LeanEconomics/LeanEconomics), Apache License 2.0:
Berge's maximum theorem (`Topology/Berge.lean`), hemicontinuity of intervals with continuous
endpoints (`Topology/IccCorrespondence.lean`), and the shape of the Bellman operator and its
contraction argument (`DynamicProgramming/Bellman.lean`, `DynamicProgramming/Blackwell.lean`).
Nothing is imported from that library; the adapted proofs are restated in this file.

Setting of Stages 995-996: `f(K) = A K^α + (1-δ)K` with `0 ≤ α < 1`, `A > 0`, `0 < δ ≤ 1`,
`K_0 ≥ 0`, `0 ≤ β < 1`, and **bounded continuous** utility `u` (`Model`). Capital stays in
`[0, M]`, `M = max(K_0, Kbar)` (Stage 996). State space `[0, M]`; feasible next capital
`Γ(k) = [0, f(k)]`.

**Topology: the sup norm on `C([0, M])`**, written `[0, M] →ᵇ ℝ` (on the compact interval every
continuous function is bounded). The space is complete.

**Berge's maximum theorem.**

* `continuous_maxValue`: the value of `max_{y ∈ Γ x} f(x, y)` is continuous for continuous `f`
  and continuous `Γ` with nonempty compact values.
* `upperHemicontinuousAt_argmax`: the maximisers are upper hemicontinuous.
* `continuous_of_upperHemicontinuous_singleton`: a single-valued upper hemicontinuous
  correspondence is continuous.
* `upperHemicontinuous_Icc`, `lowerHemicontinuous_Icc`: `x ↦ [g(x), h(x)]` is continuous for
  continuous `g ≤ h`; so `Γ` is.

**Bellman operator and value function.**

* `bellman`: `(Tv)(k) = max_{0 ≤ k' ≤ f(k)} [u(f(k) - k') + β v(k')]`, bounded continuous by Berge.
* `norm_bellman_sub`, `contracting`: `‖Tv - Tw‖ ≤ β ‖v - w‖` (monotone, discounting).
* `bellman_V`, `V_unique`: the value function `V` exists and is the unique bounded continuous
  solution of `TV = V`.
* `tendsto_iterate`: value iteration converges to `V` in the sup norm from any start.

**Finite horizons.**

* `value_succ`, `tail_feasible`, `cons_feasible`: a horizon-`T+1` plan of Stage 995 splits into a
  first choice and a horizon-`T` plan; its value is `u(c_0) + β · (rest)`.
* `iterate_isGreatest`, `horizonValue_eq`, `horizon_attained`: the horizon-`T` optimal value
  `V_T(k)` (Stage 995, from every `k ∈ [0, M]`, terminal capital free) is attained and equals the
  `T`-th Bellman iterate of `0` at `k`.
* `tendsto_horizon`, `horizon_uniform`: `V_T → V` in the sup norm, i.e. uniformly on `[0, M]`.
* `horizon_rate`: `|V_T(k) - V(k)| ≤ β^T ‖u‖ / (1 - β)`.

**Optimal policy correspondence** `policy(k) = argmax_{k' ∈ Γ(k)} [u(f(k) - k') + β V(k')]`.

* `policy_nonempty`: nonempty values.
* `policy_uhc`: upper hemicontinuous (Berge).
* `mem_policy_iff`: `k' ∈ policy(k)` iff `k' ∈ Γ(k)` attains `V(k)`.

Status: **PROVED** (bounded continuous `u`, `0 ≤ β < 1`).

**Backfill witness and NEGATIVE** (not compiled, no CI verdict in evidence).

* `witness_cons_feasible`: `cons_feasible` applied by name at `α = 1 / 2`, `A = 1`, `δ = 1`,
  start `K0 = 1`, first choice `a = 1 / 2`, horizon-`1` plan `q = (1 / 2, 0)` from `a`.
* `cons_feasible_NEGATIVE_dropping_ha`: same model with first choice `a = 2` and plan
  `q = (2, 0)` from `a`, dropping the named hypothesis `ha` (`a ≤ fK α A δ K0`); the consed
  plan's second entry `2` exceeds `fK (1 / 2) 1 1 1 = 1`, so it is not feasible from `1`.

## Not claimed

Utility unbounded below at zero consumption (log, CRRA with `σ ≥ 1`); the bounded continuous
extension of a utility given only on `[0, M]` is not formalised. Convergence of finite-horizon
optimal plans (only values). Concavity, monotonicity or differentiability of `V`. Single-valued
or continuous policy (Stage 1021 supplement `InfiniteOptimal`). Lower hemicontinuity of the
policy correspondence.
