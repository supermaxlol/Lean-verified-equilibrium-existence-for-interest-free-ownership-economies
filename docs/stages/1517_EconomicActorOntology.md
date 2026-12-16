# Stage 1517: EconomicActorOntology

# Economic actor ontology (Stage 1517)

TEER roadmap 1517--1616, Stage 1517: `EconomicActorOntology`. stage integrated in v2.33, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `ActorLedger` and `totalActorClaims` / `actorSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hdue_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `HouseholdState.wealth_sum`)
* `witness_concrete` (concrete headline instance)

**Supplied:** typed claim totals by actor kind.
**Derived:** aggregate claims, slack over obligations, NEGATIVE.


**Built on.** `HouseholdState.wealth_sum`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim that actor kinds are legally recognised anywhere. Witness numbers are stated numbers, not measurements.

**Witness and NEGATIVE.** `witness_concrete` constructs the concrete objects, satisfies every headline hypothesis, and applies `headline`; `hdue_drop_NEGATIVE` is the same-model hypothesis-drop NEGATIVE: witnessEconomy is a concrete valid one-type economy; the NEGATIVE keeps it and the link, drops hdue, and slack is not positive. Status remains PARTIAL as stated above.
