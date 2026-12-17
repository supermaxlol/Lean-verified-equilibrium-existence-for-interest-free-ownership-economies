# Stage 1728 -- GateNegativeAtlasUpdate

# Gate NEGATIVE atlas update (Stage 1728)

Integrated in v2.34. Stage 1713 atlased three
negatives (feasible-not-selected, capture-without-floor,
constant-share obstruction). Stages 1725--1727 each stopped at the
kill criterion: a new supplied field or identification would have
been needed to claim more. This gate updates the atlas with the
negatives that forced those stops, composed from published base
theorems only (no neighbouring stage is imported), so the gate verdict
rests on base proofs, not on draft claims.

**Gate verdict: NOT PASSED for unconditional closure.** Each leg
below blocks one named overclaim, in its own regime; the atlas is
a conjunction of negatives, not a joint equilibrium claim, and no
leg is identified with another leg's tuple.

1. Ownership stability is rule-conditional: at `lam = 1` shares
   are frozen (Stage 435 `pro_rata_fixed`), so convergence to the
   equal share fails from any unequal start. Blocks: unconditional
   ownership stability (Stage 1725 residual).
2. A constant saving share cannot track the owners' rule at two
   dates with different capital-output ratios (Stage 1117
   `constant_share_negative`). Blocks: constant-`s` transition as
   the owner path; `s_t → s*` still needs ratio convergence on
   `Ko`, which the base does not prove (Stage 1725 residual).
3. Tâtonnement is speed-conditional and calibration-conditional:
   gap flip at twice critical speed, frozen price at zero speed
   (Stage 1388 `adjustment_instability_NEGATIVE`), and shifting
   the demand intercept shifts the limit, so the compute price
   does not determine its discovering market (Stage 1726 residual).
4. No criterion-free welfare ranking of regimes exists: Pareto
   dominance runs in both directions across Stage 1299 exhibits
   (`no_general_ranking`). Blocks: selection by welfare without a
   supplied criterion (Stage 1727 residual).
5. Multiplicity does not select: the Stage 1283 scalar zero
   predicate has no canonical selected price
   (`selection_not_canonical`), and in the coordination regime no
   individual escape reaches the Pareto-superior equilibrium
   (Stage 1305 `no_individual_escape`). Blocks: selection read
   off multiplicity or ranking alone.

**Supplied vs derived.**

| Object | Status in this stage |
| --- | --- |
| Each leg's regime hypotheses (issuance path, market, exhibits, coordination values) | Supplied, per leg, in that leg's regime only |
| The five negatives | Derived in-proof from the named base theorems |
| Any identification between legs, or with the Stage 1656 tuple; any positive closure claim | Not claimed; gate not passed |

**NEGATIVE.** The atlas itself; `dominated_equilibrium_persists_NEGATIVE`
restates leg 5's escape obstruction as the gate's sharpest form:
ranking the equilibria (Stage 1727) does not move the economy.

**Non-vacuity.** `witness_concrete`: the negatives coexist with
inhabited positive content -- Stage 1388 witness market clears at
`20`, and Stage 1305 witness has both equilibria with payoffs
`10` against `13`.

**Strict witness/NEGATIVE.** `concrete_atlas_witness` applies the atlas legs at concrete values: unit issuance and unequal start, equal unit ratios are excluded by the ratio leg hypothesis, witness market at price `0`, and the two exhibit legs. `ratio_drop_NEGATIVE` drops the distinct-ratio hypothesis; that leg conclusion fails. No hollow leg; legs remain separate regimes.

**Status: PARTIAL gate (COMPOSE of negatives).** Proved as stated;
it proves no positive equilibrium claim and the unconditional
closure gate remains not passed. Survivors after 1725--1728:
owner-path ratio convergence, derived (not calibrated) compute
price discovery, and a supplied welfare criterion with selection
dynamics for the joint tuple.
