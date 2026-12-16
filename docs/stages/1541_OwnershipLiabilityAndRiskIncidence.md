# Stage 1541: OwnershipLiabilityAndRiskIncidence

# Ownership liability and risk incidence (Stage 1541)

TEER roadmap 1517--1616, Stage 1541: `OwnershipLiabilityAndRiskIncidence`. stage integrated in v2.33, not
integrated into the formal library. Overlap class and exact reuse are in
`OVERLAP_AUDIT_1517_1616.md`. This file proves only the stated scalar
layer; it does not redefine the canonical state, the viability kernel,
ESC settlement, organs, or Gamma.

**Results.**

* `LiabilityLedger` and `liabilityTotal` / `liabilitySlack`
* `total_eq`, `slack_pos_iff`, `slack_nonneg_of_due_le_total`
* `hlink_drop_NEGATIVE` (NEGATIVE)
* `headline` (proof uses `LimitedLiability.split`)
* `witness_concrete` (concrete headline instance)

**Supplied:** loss shares and covers.
**Derived:** liability total, slack over loss due, NEGATIVE.


**Built on.** `LimitedLiability.split`, used directly in the `headline` proof; the scalar quantity is linked to the existing quantity by hypothesis, not conjoined as a separate leg.

**Status: PARTIAL.** Scalar layer complete as stated; joining to the full
TEER state dynamics, measured quantities, and neighbouring stages
(prose-cited only, not imported) is not done.

**Not claimed.** no claim liability caps are enforceable as stated. Witness numbers are stated numbers, not measurements.

**Witness and NEGATIVE.** `witness_concrete` constructs the concrete objects, satisfies every headline hypothesis, and applies `headline`; `hlink_drop_NEGATIVE` is the same-model hypothesis-drop NEGATIVE: the witness applies headline at n = 50, f = 10; the NEGATIVE keeps hn and the ledger, drops hlink at n = 10, and the slack identity fails. Status remains PARTIAL as stated above.
