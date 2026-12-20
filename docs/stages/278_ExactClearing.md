# Stage 278 — Exact market clearing in the general Arrow–Debreu economy

Status: PROVED

Lean 4.35 / Mathlib, 3 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. The stage-261 source is inlined.

Setting: the stage-261 private-ownership economy (several firms, compact convex
production sets containing zero, strictly positive endowments, continuous quasi-concave
utilities, unbounded consumption sets), with at least one household.

- `exact_equilibrium` — if utilities are strictly monotone (and satisfy the stage-261
  strict-convexity condition), there are prices in the simplex with EVERY price strictly
  positive, profit-maximising production plans and utility-maximising consumption plans
  such that supply equals demand in every market.

Reading: stage 261 allowed excess supply of goods with zero price. With strictly monotone
utilities no price is zero, so the inequality becomes an equality.

Limits: strict monotonicity is assumed in every good for every household. Finitely many
goods, households and firms.

Four tests: `witness_exact_equilibrium` constructs a concrete economy
(one household, one firm, two goods, utility x 0 + x 1, endowment 1 in each
good, full ownership share, production set {0}), proves the semi-strict
quasi-concavity and strict monotonicity hypotheses, then applies the
headline. `exact_equilibrium_NEGATIVE` drops the named hypothesis `hmono`
(strict monotonicity): with utility x 0 only, semi-strict quasi-concavity
still holds, but no strictly positive prices with exact clearing exist,
since clearing forces consumption ![1, 1] and ![1 / p 0, 0] is affordable
and strictly better. Composition with earlier stages remains OPEN: the
stage-261 source is inlined and this module does not import the stage-261
module. Hollow test: existence is derived through the inlined competitive
equilibrium theorem, not supplied. No statement changed.
