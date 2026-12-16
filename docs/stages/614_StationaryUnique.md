# Stage 614 — StationaryUnique

Status: PROVED

File: [`formal/StationaryUnique.lean`](../../formal/StationaryUnique.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 3 linter warnings, not errors).

It imports 613.

Any probability law π' of shares that is stationary, π' = (ν ⊗ π').map Φ, and sits on shares above the floor ε/D,
equals π = law of 612's backward limit. Coupling proof with Lebesgue integrals (no integrability conditions):
`head_shift_law`, `Z_measurable₂`, `g_succ` (one more backward step = one more averaging), `stat_iter`
(∫ gₙF dπ' = ∫ F dπ'), two dominated-convergence limits (612 `Z_tendsto` + `Zlim_indep`), then Mathlib's
`ext_of_forall_lintegral_eq_of_IsFiniteMeasure`.

With 612–613: for the all-contribute share chain with i.i.d. states, a stationary law EXISTS and is UNIQUE (among
laws above the floor). Convergence in law from every start is stage 615 (`ShareLawConvergence`).
