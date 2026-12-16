# Stage 1535: PhysicalReproductionExistence

# Physical reproduction inequality (Stage 1535)

Status: PARTIAL. The headline proves `c ≤ c / (1 - a)` under its hypotheses. The module name says Existence. The proved content is that inequality and the bridge corollary below.

TEER roadmap 1517--1616, Stage 1535: `PhysicalReproductionExistence`. stage integrated in v2.33, not
integrated into the formal library. Overlap class DUPLICATE-bridge in
`OVERLAP_AUDIT_1517_1616.md`: the headline content is already proved in
the existing programme, so this file is reduced to a bridge/interface
corollary of `SelfReproduction.one_good_stock` plus a NEGATIVE and a witness. No duplicate scalar
layer is kept, and the canonical state, viability kernel, ESC
settlement, organs, and Gamma are not redefined.

**Results.**

* `headline` (bridge corollary; proof uses `SelfReproduction.one_good_stock`)
* `ha0_drop_NEGATIVE` (NEGATIVE)
* `witness_concrete`

**Status: PARTIAL.** Bridge/interface only as stated; no independent
stage content is claimed beyond the corollary, NEGATIVE, and witness.

**Witness and NEGATIVE.** `witness_concrete` constructs the concrete objects, satisfies every headline hypothesis, and applies `headline`; `ha0_drop_NEGATIVE` is the same-model hypothesis-drop NEGATIVE: the witness applies headline at a = 1/4, c = 6; the NEGATIVE keeps ha and hc, drops ha0 at a = -1, and the inequality fails. No division by zero is used. Status remains PARTIAL as stated above.
