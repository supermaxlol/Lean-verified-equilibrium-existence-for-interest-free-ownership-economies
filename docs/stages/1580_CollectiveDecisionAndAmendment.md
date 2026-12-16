# Stage 1580 - CollectiveDecisionAndAmendment

# CollectiveDecisionAndAmendment (Stage 1580)

TEER roadmap 1517--1616, Stage 1580: `CollectiveDecisionAndAmendment`. Integrated stage. Overlap-audit class: DUPLICATE-bridge. It does not redefine the canonical state, the viability kernel, ESC settlement, ownership rights, organs, or Gamma. No parallel scalar template layer is defined in this file.

**Headline.** `headline` is wired directly to the existing theorem `VotingRulesOnMenu.majority_beats_characterisation` (imported from `VotingRulesOnMenu`): it is the successor characterisation leg of the majority-beats theorem. The earlier beats-characterisation leg was definitional (`Iff.rfl` in the imported proof) and has been replaced. There is no token cited leg and no conjunction with an unrelated scalar margin.

**Witness.** `witness_concrete` is a concrete headline-model witness: shares `3 / 5, 1 / 5, 1 / 5`, agenda challenger adopted through holder `0`.

**NEGATIVE.** `menu_membership_dropped_NEGATIVE` is a same-model hypothesis-drop counterexample: status quo outside the menu makes the successor characterisation fail.

**Four tests.** Real witness: `witness_concrete` above. Same-model NEGATIVE: `menu_membership_dropped_NEGATIVE` above. Composition: the `headline` proof applies `VotingRulesOnMenu.majority_beats_characterisation`. Hollow test: the earlier definitional beats headline was replaced by the substantive successor leg of the same imported theorem.

**Results.** `witnessMenu`, `badMenu`, `headline`, `menu_membership_dropped_NEGATIVE`, `witness_concrete`.

**Changed statements.** removed scalar template declarations `AmendmentVote`, `amendmentMargin`; replaced `support_below_quota_NEGATIVE` with `menu_membership_dropped_NEGATIVE`; replaced the scalar `witness_concrete` with a concrete headline-model witness; changed the `headline` statement as described above.

**Supplied:** the hypotheses of `VotingRulesOnMenu.majority_beats_characterisation` at the witness and NEGATIVE instances. **Derived:** the headline corollary, its concrete witness instance, and the NEGATIVE boundary.

**Built on.** `VotingRulesOnMenu`: `VotingRulesOnMenu.majority_beats_characterisation`, applied in `headline`.

**Status: PARTIAL.** The bridge/interface layer above is complete as stated. **OPEN:** deriving collective-decision menus and agendas from primitives; this remains a duplicate bridge.

**Not claimed.** No new proof of `VotingRulesOnMenu.majority_beats_characterisation`, no measured-economy claim, and no claim that the witness numbers are measurements.
