# Stage 1054: CollusionWithholding (collusion, manipulation and withholding)

File: [`formal/CollusionWithholding.lean`](../../formal/CollusionWithholding.lean) (12 audited declarations; imports Mathlib, `AdversarialEvidenceGE`, `StakeSlash`, `SidePayments`, `PivotalAttester`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Evidence holders who may withhold, and attesters who may collude.

**Results.**

* `skeptical_default_discloses`, `unravels`: with withheld evidence read as the lowest withheld value, no withholder gains, and unless all withholders hold the same value someone strictly gains by disclosing.
* `favourable_default_withholds` (NEGATIVE): a default above the true value makes withholding pay.

* `withholds_pivotal_composition`: `favourable_default_withholds` composed with Stage 547's `pivotal_547`, applied in the proof (not merely cited); witness at `v = 1`, `d = 3`, `g = -1`; NEGATIVE drops `v < d` and the withholding gain is not positive. PARTIAL integration: the Stage 855, 541 and 560 aliases remain not used in proofs.

**Built on.** Stage 855 (`collusion_855`, `low_stake_855`, `collusion_proof_855`), Stage 541 (`collusive_541`), Stage 560 (`side_payments_560`), Stage 547 (`pivotal_547`).

Status: **PROVED**.

Boundary: these results follow from the evidence system's assumptions; they do not show that witnesses are truthful.

## Not claimed

Detection of collusion.
