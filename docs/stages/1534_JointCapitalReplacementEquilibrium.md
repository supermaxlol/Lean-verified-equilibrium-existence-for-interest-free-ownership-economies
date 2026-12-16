# Stage 1534: JointCapitalReplacementEquilibrium

# Joint capital replacement (Stage 1534)

TEER roadmap 1517--1616, Stage 1534: `JointCapitalReplacementEquilibrium`. stage integrated in v2.33, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `JointReplacement` and `jointTotal` / `jointSlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `CapacityReplacement.gap_closed`)
* `witness_concrete` (concrete headline instance)

**Supplied:** sector stocks and replacements.
**Derived:** joint total, slack over joint due, NEGATIVE.


**Built on.** `CapacityReplacement.gap_closed`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim sectors replace simultaneously in practice. Witness numbers are stated numbers, not measurements.

**Witness and NEGATIVE.** `witness_concrete` constructs the concrete objects, satisfies every headline hypothesis, and applies `headline`; `hlink_drop_NEGATIVE` is the same-model hypothesis-drop NEGATIVE: the witness applies headline at depreciation 1/2, investment 25, initial stock 100; the NEGATIVE keeps the rate and ledger, drops hlink at initial stock 50, and the slack identity fails. Status remains PARTIAL as stated above.
