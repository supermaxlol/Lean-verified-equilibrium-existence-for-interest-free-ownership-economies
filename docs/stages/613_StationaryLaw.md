# Stage 613 — StationaryLaw

Status: PARTIAL (aligned to the `formal/StationaryLaw.lean` file header; this note previously said PROVED)

File: [`formal/StationaryLaw.lean`](../../formal/StationaryLaw.lean). Axiom audits: 5 qualified `#print axioms` (`StationaryLaw.shift_preserves`, `StationaryLaw.head_indep_shift`, `StationaryLaw.stationary`, `StationaryLaw.stationary_witness`, `StationaryLaw.stationary_NEGATIVE`); `evidence/axioms/StationaryLaw.txt` records only `propext`, `Classical.choice`, `Quot.sound` for each, no `sorryAx`.

It imports 612 and
`Mathlib.Probability.Independence.InfinitePi`.

i.i.d. states with law ν, sequence law μ = infinitePi (fun _ ↦ ν); Φ(a, z) = next z (g a) (e a), assumed measurable.

* `shift_preserves`: μ.map shift = μ (Mathlib `map_infinitePi_infinitePi_of_inj`, f = Nat.succ).
* `head_indep_shift`: ω 0 ⟂ shift ω (Mathlib `iIndepFun.indepFun_set` on {0}, {n | 0 < n}).
* `Z_measurable`: backward iterates measurable (induction).
* `stationary`: π := μ.map Zlim satisfies π = (ν ⊗ π).map Φ, i.e. π is a stationary law of the share chain.

This closes the product-measure step left on paper in 612. Existence of a stationary
law for the all-contribute share chain with i.i.d. states is therefore no longer paper-only.
Limits (actual): the headline `stationary` assumes `Bounds g e G ε D`, joint measurability
`Measurable (Φ g e)`, `Nonempty A`, and a reference start above the floor `ε / D` summing to `1`;
i.i.d. states are built into the product law. This stage alone does not prove uniqueness or
convergence in law: those are stages 614 and 615 respectively, under their own stated hypotheses.

## Witness and NEGATIVE

Witness: `stationary_witness`.
There are two households and two states.
The state law is the point mass at state `0`.
Returns and contributions are `1` in every state.
Starting shares are `1 / 2` and `1 / 2`.
Every headline hypothesis is checked. The headline is then applied.

NEGATIVE: `stationary_NEGATIVE`.
The contribution floor in `Bounds` is dropped.
Returns are `1` and contributions are `0`.
The backward limit then depends on the starting shares.
This refutes independence of the limit from the start.
It does not refute existence of a stationary law in this case.
No stronger NEGATIVE for the existence headline is claimed.
