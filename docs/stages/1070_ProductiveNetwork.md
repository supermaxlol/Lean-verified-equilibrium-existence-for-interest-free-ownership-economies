# Stage 1070: ProductiveNetwork (a general productive network)

File: [`formal/ProductiveNetwork.lean`](../../formal/ProductiveNetwork.lean) (11 audited declarations; imports Mathlib, `StationaryOwnershipEquilibrium`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `fixed_nonpos`, `fixed_zero`: in a productive network, `d ≤ A d` forces `d ≤ 0`, and `d = A d` forces `d = 0`.
* `leontief_unique`, `network_output`: every non-negative final demand is served by exactly one gross output, and it is non-negative.
* `value_added_identity`: value added over gross output equals the value of final demand, at any prices.

**Built on.** Stage 876 (`leontief_876`, `prices_876`, `no_output_876`).

* `network_output_composition` (fix-brief alias round, PARTIAL integration): `network_output` composed with Stage 876's `leontief_solution` (`leontief_876`), applied in the proof; qualified `#print axioms` lines were also added for the three aliases. The witness is one good with input coefficient `1 / 2` and final demand `1`; the NEGATIVE drops the named hypothesis `hP` (`Productive`): coefficient `1` with demand `1` admits no serving output. `prices_876` and `no_output_876` remain aliases not used in proofs.

Status: the formal header states no PROVED/PARTIAL label (substitution,
choice of technique and a derivation of productivity not claimed; the
composition is labelled PARTIAL integration in-file). Label mismatch
flagged: this note previously said **PROVED**, which has no counterpart in
the formal header; no label is upgraded or asserted beyond the header.
Witness and NEGATIVE were already in-file
(`network_output_composition_witness`, applying
`network_output_composition` by name at one good, coefficient `1 / 2`,
demand `1`, and `network_output_composition_NEGATIVE`, dropping the named
hypothesis `hP` while non-negativity of the matrix and demand still hold),
so this round changed only this note (label alignment; count verified 11).

## Not claimed

Substitution between inputs and choice of technique. Productivity is assumed.
