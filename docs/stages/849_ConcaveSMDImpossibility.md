# Stage 849 — ConcaveSMDImpossibility (exact concave decomposition fails for continuous non-Lipschitz excess demand)

Status: NEGATIVE

File: [`formal/ConcaveSMDImpossibility.lean`](../../formal/ConcaveSMDImpossibility.lean) (6 audited declarations; imports ConcaveRevealed). Status: **compiled** (fresh build of the release in CI: 0 errors, 0 warnings, standard axioms only, no sorryAx)

## Why this stage

Stages 763 (`ConcaveRevealed`) and 783 (`ConcaveApprox`) established that on the `ε`-interior `Pε` of the price
cap, every Lipschitz Walrasian excess demand admits an exact finite decomposition into continuous, monotone,
concave utilities, and every continuous Walrasian excess demand is uniformly approximated within any `δ > 0` by a
finite concave economy. Whether a continuous, non-Lipschitz excess demand admits an **exact** finite concave
decomposition remained open. This stage resolves the question **negatively and unconditionally** in two goods.

## Proved

- **`concave_multiplier`**: without Hahn–Banach or topology, any concave utility `U` on a convex domain `X`
  (covering both Stage 763's `Set.univ` trade space and standard non-negative consumption `c = ω + y ≥ 0` with
  `ω > 0`) maximized at `x₀` (`dot p x₀ = 0`) and strictly increasing along `+1` admits an exact multiplier `λ > 0`
  satisfying `U y ≤ U x₀ + λ * dot p y` for all `y ∈ X`.
- **`two_good_midpoint_pos`, `two_good_midpoint_neg`, `grid_second_diff_cancel`**: along the unit-circle price arc
  `p(θ) = (cos θ, sin θ)` for `Fin 2`, every budget-balanced trade has scalar form `z(θ) = f(θ) (sin θ, −cos θ)`.
  For any concave consumer, `θ ↦ f(θ) / λ(θ)` is monotone non-decreasing, so `f` changes sign at most once; on any
  constant-sign subinterval `[a₀, b₀]`, combining three-point Afriat inequalities at `a < m < b` with an exact
  uniform-grid telescoping cancellation bounds `|∑_k (f(m_k) − (f(t_k) + f(t_{k+1})) / 2)|` uniformly in the grid size `N`.
- **`wave_grid_sum`, `non_lipschitz_no_concave_decomp`**: for the Takagi-type sawtooth wave
  `W(x) = ∑' j : ℕ, (1/2)^j * saw(4^j * x)` (`saw x = arccos(cos(2 π x)) / (2 π)`), the Walrasian excess demand
  `zWave(p) = W(arctan(p 1 / p 0)) * (p 1, −p 0)` is continuous and bounded on `Pε` and obeys Walras' law
  `dot p (zWave p) = 0`, yet on every 4-adic subinterval its `4^n`-grid second-difference sum equals
  `2^n / 2^(r + 1) → +∞`. Therefore `zWave` cannot be written as the sum of utility-maximising trades of **any**
  finite number of consumers with concave, strictly increasing-in-`1` utilities on any convex consumption domain
  (including both `Set.univ` and `ℝ_+²`).

## Boundary

- Together with Stages 763 (exact for Lipschitz) and 783 (uniform approximation for continuous) and Stages 647–648
  (exact for continuous with strictly quasi-concave utilities), this completely closes the concave SMD problem:
  exact finite concave rationalisation of merely continuous Walrasian excess demand is **false** in general.
