# Stage 800 — ReducedContinuity and LaterClose (continuity of the reduced date equilibrium, and later-date claims priced forward)

Status: PROVED

Files: [`formal/ReducedContinuity.lean`](../../formal/ReducedContinuity.lean) (6), [`formal/ReducedGraph.lean`](../../formal/ReducedGraph.lean) (6), [`formal/ReducedBox.lean`](../../formal/ReducedBox.lean) (6), [`formal/LaterAssembly.lean`](../../formal/LaterAssembly.lean) (5), [`formal/ReducedJoint.lean`](../../formal/ReducedJoint.lean) (5), [`formal/LaterJoint.lean`](../../formal/LaterJoint.lean) (4), [`formal/LaterClose.lean`](../../formal/LaterClose.lean) (3). Status: **compiled** (fresh build of the release in CI: 0 errors, 35 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

## Proved (parts 1–4)

- **Uniqueness of the reduced outcome (753).** Weights, state wealths and issue volumes are unique at every
  admissible `(y, S)`. Unheld prices are not unique, so they are left out of the outcome.
- **Closed equilibrium condition.** On positive weights and prices, `IsEq` equals a finite list of closed conditions,
  with complementary slackness written as `u (q − resv) = 0`.
- **(G1) `ReducedBox.reduced_cont`.** For fixed date primitives (`θ, K, π > 0`, `Σ π = 1`, `R ≥ 0`, every issue pays in
  some state), the reduced equilibrium is continuous in (reserve income, savings) on `{y > 0, S > 0}`. Proof: every
  equilibrium over a compact box of `(y, S)` lies in one compact outcome box with positive weights and prices
  (price ceiling `max(c + K/θ, ΣS/K)`, price floor from the first-order conditions, weights `S ≤ w ≤ q̄(W̄ + y)/r*`),
  so the graph is closed in a compact range and 651's `cont_of_unique` applies.
- **(G2, fixed date technology) `LaterAssembly.later_fixed`.** Fix the issue menu and let primitives depend only on
  the shock. Then 788's gated date map equals an explicit function of the state and the reduced equilibrium
  (`gnext_eq`). That function is continuous on admissible states (`Fx_cont`), including the pro-rata claims payment
  where total claims vanish (`pay_contOn`). So 799's hypothesis holds, and the whole later-date fund-payout stream is
  priced by 795 (iii) forward valuation. Hypotheses: continuity of the planner rules (retention `Lam`, income
  `Inc`, admitted claims `adm`) and of the coupon `g` on admissible states.

## Proved (parts 5–6)

- **`ReducedJoint.joint_cont`.** The reduced equilibrium is continuous JOINTLY in the primitives `(θ, K, c, π, R)` and
  in `(y, S)`, on all admissible points. Route: scalar bounds on the primitives give one outcome box (`ubox`). Near
  any admissible point, a small closed ball intersected with `{Σ π = 1, R ≥ 0}` is compact and the bounds hold on it.
  The closed graph then gives continuity there (`contOn_compact`).
- **`LaterJoint.later_joint`.** G2 with primitives depending on installed capacity and beliefs, continuously on
  admissible states. The menu stays fixed.

## Closed (part 7: `LaterClose`)

- **Menu.** `menu_const`: a menu locally constant in installed capacity is constant on all admissible capacities
  (`X ≥ 0` is convex, hence connected). G2's menu condition is therefore the fixed-menu case, covered by
  `later_joint`. A menu that genuinely jumps is not locally constant, and no continuity is claimed for it.
- **State-dependent certificates (NEGATIVE).** `cert_breaks`: with a step `p ↦ p + 1` (continuous) and the closed
  certificate `p ≥ 0`, the first gated state is `p + 1` for `p ≥ 0` and `p` for `p < 0`, which jumps at 0. So 799 (i)
  does not extend to certificates that read the state; the restriction is necessary, not a gap in the proof.
- **Per-unit claim.** `unit_forward`: a claim to one unit of issue `i`, paying that issue's date dividend
  `g · R` per unit along the gated path, is priced by 795 (iii), with state-dependent primitives. This closes the
  per-unit item without a pro-rata version of 788: the per-unit dividend does not depend on the non-unique
  individual holdings.

## Status

Nothing in the later-date programme is left open. The certificate case is settled negatively (a counterexample),
and the menu case is settled by reduction to the fixed menu.

## Backfill witness and NEGATIVE

- `witness_800` (in `formal/ReducedContinuity.lean` only): complementary slackness at
  `u = 2`, `r = q = 1`, and total spending for one household/one issue (`Fin 1`, price
  `3`, holding `2`, savings `6`); applies `slack_iff` (i) and `spend_total` (ii) by
  name. The equilibrium-box bounds (iii)–(vi) and the continuity theorem itself are not
  instantiated by this witness.
- `negative_800_drop_hu`: same slackness model with `r = 0`, `q = 1`, `u = -1`,
  dropping `slack_iff`'s named hypothesis `hu` (`0 ≤ u`); the implication holds
  vacuously while `(-1) * (1 - 0) ≠ 0`, so the equivalence fails.
- Qualified `#print axioms` lines for both declarations were added.
- Label alignment: **mismatch flagged** — this note says PROVED for Stage 800 as a whole
  across seven files (parts 1–7), but the `ReducedContinuity.lean` header itself says
  "(draft, part 1)" and "Not yet: closedness of the graph, and the continuity theorem
  itself", and carries no Status label. The note label is retained for the seven-file
  stage only as flagged; it is not aligned to this file's header.
- Verification honesty: these backfill additions are **not compiled** (no local build run
  for them) and their axiom audits are **not in evidence**; the compiled/audited counts
  above predate the additions and do not cover them. CI is the verdict.
