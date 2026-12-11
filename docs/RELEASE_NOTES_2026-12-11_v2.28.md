# Release notes: 11 December 2026 (v2.28)

Extends v2.27 (805 modules, 5,436 audited declarations) with Stages 963–983 (21 modules, 83 audited
declarations). No earlier module is changed.

- Modules: 826 (was 805). Audited declarations: 5,519 (was 5,436).
- The new modules build with 0 errors and 0 warnings, no `sorryAx`, and every audited declaration
  depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Why this release

The v2.27 roadmap asked for what remained open after the transition and tie-split results: which
split many savers reach, the joint fixed point where the holder's hours feed back into output and
wages, and optimality with partial depreciation. This release does each of these in the senses
stated below.

## What is new

| Area | What is proved | Stages |
|---|---|---|
| Two savers converge | The two-saver share map is increasing and keeps shares in `[0, 1]` (`g_mono`, `g_mem`); the share path is monotone and reaches the unique split of Stages 961–962 from any start, strictly between `1/2` and `1` for the more frugal saver (`converges`, `converges_frugal`) | 963, 964 |
| Many savers settle | With any number of savers at fixed saving fractions, the stationary split reduces to one number `M` (`fixed_form`, `of_form`), exists by continuity (`exists_fixed`) and is unique (`unique`); shares are ordered by saving fraction with the equal-issuance floor (`order`, `floor`), equal exactly when saving is equal (`uniform`), unmoved by a common saving shock (`path_scale`), and every share is capped strictly below 1 with the saving mass between the smallest and largest fractions (`ceiling_lt_one`, `mass_le`, `le_mass`) | 967–973 |
| Labour solved jointly | Total labour with the holder's feedback is pinned down in both the interior and corner cases (`fixed`, `idle_if`), and responds to worker labour and capital income as partial substitutes (`hours_fall`, `total_rises`); at the stationary state, labour, wages and capital are solved together with output paid out exactly (`joint`, `resources`); whether the holder works depends only on deep parameters, not productivity (`works_iff`, `labour_share`), and the joint stationary state is unique (`unique`) | 965, 966, 974–978 |
| Ramsey optimality | With partial depreciation the resource function is concave with the gross return as its slope (`fK_concave`); Euler plus transversality is enough for optimality against every feasible path (`optimal`); staying at the patient stock is optimal from that start (`stay_optimal`); the patient stock lies strictly below the golden-rule stock (`below_golden`); and consumption rises or falls along an Euler path exactly when next capital is below or above the patient stock (`cons_rises_iff`, `cons_falls_iff`) | 979–983 |

So the two-saver split is now reached from any start, many savers have exactly one stationary split
ordered by frugality, chosen labour is solved jointly with wages and capital at the stationary
state, and optimality with partial depreciation is characterised even though no closed-form
optimal path away from the stationary stock is known.

## Not claimed

- Convergence of the many-saver share path from any start for more than two savers, and rates of
  convergence; the many-saver results are about the stationary split with fixed saving fractions.
- The optimal path from `K_0 ≠ K*_δ` when `δ < 1`: existence and convergence of an Euler path with
  transversality from arbitrary starts are not proved (sufficiency and stationary optimality only).
- The transition with chosen labour to the joint stationary state; the joint loop is closed at the
  stationary state only.
- The equilibrium transition with several saving households along a Ramsey path.
