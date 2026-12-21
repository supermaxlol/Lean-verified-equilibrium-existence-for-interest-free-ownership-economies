# Stage 1082: CoalitionBargaining (coalitions and bargaining)

File: [`formal/CoalitionBargaining.lean`](../../formal/CoalitionBargaining.lean) (11 audited declarations; imports Mathlib, `NashBargaining`, `OwnershipFundCore`, `EquilibriumCore`). Evidence status for this backfill round: not compiled, no CI verdict in evidence.

**Results.**

* `nash_split_best`, `nash_split_unique`: the even split of the surplus above disagreement payoffs is the unique maximiser of the Nash product.
* `nash_split_ir`: each party gets at least its disagreement payoff when the surplus covers both.
* `outside_option_helps`: a better outside option raises a party's share by half the improvement.

**Built on.** Stage 247 (`nash_247`) is a generic strictly-concave unique-maximiser lemma; it does not model a disagreement point or the Nash product, so it is not itself a Nash bargaining solution. Stage 863 (`core_efficient_863`, `core_rational_863`), Stage 265 (`not_blocked_265`).

* `nash_core_composition` (fix-brief alias round, PARTIAL integration): `nash_split_best` and `nash_split_ir` composed with Stage 863's core projections (`core_efficient_863`, `core_rational_863`), applied in the proof; qualified `#print axioms` lines were also added for the four aliases. The witness has surplus `4`, disagreement payoffs `1` and `1`, and a two-player core allocation paying `1` each in a game worth each coalition's size; the NEGATIVE drops the named hypothesis `h` (`d1 + d2 ≤ S`): surplus `1` against disagreement payoffs `1` and `1` gives split `1 / 2`, below party 1's disagreement payoff, with the core hypothesis retained. `nash_247` and `not_blocked_265` remain aliases not used in proofs, and the core allocation is supplied, not derived from the split.

Status: the formal header states no PROVED/PARTIAL label (two parties only; coalitions of more than two are not claimed there; the composition is labelled PARTIAL integration in-file). Label mismatch flagged: this note previously said **PROVED**, which has no counterpart in the formal header; no label is upgraded or asserted beyond the header. Witness and NEGATIVE were already in-file (`nash_core_composition_witness`, applying `nash_core_composition` by name at surplus `4`, disagreement payoffs `1` and `1`, with a two-player core allocation, and `nash_core_composition_NEGATIVE`, dropping the named hypothesis `h` (`d1 + d2 ≤ S`) at surplus `1` while the core hypothesis is retained), so this round changed only this note (label alignment; count verified 11).

## Not claimed

New bargaining results for more than two parties.
