# Stage 614 — StationaryUnique

Status: PARTIAL (aligned to the `formal/StationaryUnique.lean` file header; this note previously said PROVED)

File: [`formal/StationaryUnique.lean`](../../formal/StationaryUnique.lean). Axiom audits: 5 qualified `#print axioms` (`StationaryUnique.g_succ`, `StationaryUnique.stat_iter`, `StationaryUnique.unique`, `StationaryUnique.unique_witness`, `StationaryUnique.unique_NEGATIVE`); `evidence/axioms/StationaryUnique.txt` records only `propext`, `Classical.choice`, `Quot.sound` for each, no `sorryAx`.

It imports 613.

Any probability law π' of shares that is stationary, π' = (ν ⊗ π').map Φ, and sits on shares above the floor ε/D,
equals π = law of 612's backward limit. Coupling proof with Lebesgue integrals (no integrability conditions):
`head_shift_law`, `Z_measurable₂`, `g_succ` (one more backward step = one more averaging), `stat_iter`
(∫ gₙF dπ' = ∫ F dπ'), two dominated-convergence limits (612 `Z_tendsto` + `Zlim_indep`), then Mathlib's
`ext_of_forall_lintegral_eq_of_IsFiniteMeasure`.

With 612–613: for the all-contribute share chain with i.i.d. states, a stationary law EXISTS and is UNIQUE (among
laws above the floor). Convergence in law from every start is stage 615 (`ShareLawConvergence`).
Limits (actual): the headline `unique` assumes `Bounds g e G ε D`, joint measurability
`Measurable (Φ g e)`, `Nonempty A`, a reference start above the floor `ε / D` summing to `1`, and a
candidate probability law that is stationary and sits a.e. above the floor summing to `1`. Uniqueness
outside that floor-supported class is not claimed.

## Witness and NEGATIVE

Witness: `unique_witness`.
It uses the stage 613 witness chain.
The candidate law is the point mass at shares `1 / 2` and `1 / 2`.
That point mass is stationary and sits above the floor.
Every headline hypothesis is checked. The headline is then applied.
The conclusion identifies the point mass with the backward limit law.

NEGATIVE: `unique_NEGATIVE`.
The contribution floor in `Bounds` is dropped.
Returns are `1` and contributions are `0`.
The point mass at shares `3 / 4` and `1 / 4` is stationary.
It sits above the floor.
It is not the backward limit law from shares `1 / 2` and `1 / 2`.
So uniqueness fails.
