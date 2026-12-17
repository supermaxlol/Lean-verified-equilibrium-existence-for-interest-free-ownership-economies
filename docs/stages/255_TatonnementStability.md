# Stage 255 — Stability of price adjustment under the weak axiom

Status: **OPEN**. Only a Lyapunov distance result under Walras law, the weak axiom, a supplied equilibrium and a supplied path. Convergence is not proved. Those axioms force excess demand to zero. This is not stability evidence for nonzero excess demand.

Lean 4.35 / Mathlib, 6 declarations, all `[propext, Classical.choice, Quot.sound]`. Mathlib-only.

Setting: excess demand `z` with Walras' law and the weak axiom (the form used by
`equilibrium_unique_of_warp`), an equilibrium `pstar`, and any price path with `dp/dt = z p`.

- `warp_value_pos`, `warp_value_nonneg` — the equilibrium price values excess demand
  positively away from equilibrium.
- `lyapunov_deriv`, `lyapunov_value` — the squared distance to `pstar` has derivative
  `-2 * pstar · z (p t)`.
- `distance_deriv_neg` — that derivative is strictly negative off equilibrium.
- `tatonnement_distance_antitone` — the distance to equilibrium never increases.

Limits: monotone (Lyapunov) stability only; convergence is stage 259. Conditional on the
weak axiom: stability without such a condition is false.

Batch H: `distance_deriv_neg_NEGATIVE` drops the weak axiom and keeps Walras law: rotation excess demand gives Lyapunov derivative expression 2 at the stated price, not negative. `witness_distance_antitone_trivial` is the zero excess demand witness and is trivial. Status remains OPEN. Convergence for nonzero excess demand is not proved.
