# Stage 1038: NonStationaryEquilibrium (non-stationary infinite-horizon equilibrium for stated classes)

File: [`formal/NonStationaryEquilibrium.lean`](../../formal/NonStationaryEquilibrium.lean) (15 audited declarations; imports Mathlib, `InfiniteEquilibrium`, `InfiniteOptimal`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Stages 1021-1022 proved existence and uniqueness of infinite-horizon equilibria and convergence to
a stationary state. This stage shows, for stated classes, that these equilibria include
non-stationary ones, and adds a class with time-varying technology. Nothing about the earlier
classes is reproved.

**Class A. Constant saving share** (Stage 1021's `InfEq`, `λ < 1`, a Stage 1015 stationary state
`(K*, x*)`).

* `not_constant`: an equilibrium with `K_0 ≠ K*` has non-constant capital (it converges to `K*`
  by Stage 1016). `shares_not_constant`: one with `x_0 ≠ x*` has non-constant shares.
* `exists_nonstationary`: from every `K_0 > 0` with `K_0 ≠ K*` and every `x_0` on the simplex
  there is exactly one equilibrium, and it is non-stationary.
* `stationary_iff_start`: the equilibrium is constant exactly when `(K_0, x_0) = (K*, x*)`.

**Class B. Optimal saving with bounded, strictly concave, nondecreasing utility** (Stage 1021
supplement `InfiniteOptimal`, `β > 0`).

* `optimal_stationary_iff`: the unique optimal plan from `k` is constant exactly when `g(k) = k`,
  with `g` the policy function.
* `optimal_nonstationary`: from `K_0` the optimum exists, is unique, and is non-stationary exactly
  when `g(K_0) ≠ K_0`. This is a planner's optimum, not a decentralised equilibrium.

**Class C. Time-varying technology.** Stage 1021's economy with technology `A_t > 0` at date `t`
(`TechEq`).

* `hypAt`: Stage 1006's hypotheses hold at each date with `A_t` in place of `A`.
* `capT`, `capT_pos`, `wT_pos`, `γT_pos`, `techPath`: Stage 1014's forward recursion with `A_t`
  gives an equilibrium from every `K_0 > 0` and `x_0` on the simplex.
* `L_eq`, `techUnique`: labour is the within-period equilibrium at `(A_t, K_t)`, and the
  equilibrium is unique.
* `const_iff`, `const_path`: with constant technology `TechEq` is `InfEq`, and the recursion is
  Stage 1014's path.
* Only `A_t > 0` is used. Bounds `0 < a ≤ A_t ≤ b` are not needed for existence or uniqueness.

Status: **PARTIAL** overall. Classes A and C are proved for the Stage 1014 economy with constant saving share and given `κ_i`, `m_i` (so they inherit Stage 1015's PARTIAL inputs). Class B: the optimum is characterised, but
which starts are fixed points of `g` is not computed, and the optimum is not decentralised.

## Not claimed

Convergence or boundedness of the time-varying-technology path. Monotone convergence of the Class A
path, or that it never reaches `K*` in finite time. Optimal saving in the economy with endogenous
labour and shares (still **OPEN**, Stage 1021). Log or CRRA utility with `σ ≥ 1` in Class B.

Update (Stage 1119): the decentralisation half of Class B. A positive path with Euler supergradients and transversality is both a competitive equilibrium and the unique optimum, for any concave utility. Existence of those supergradients for the optimum stays open.
