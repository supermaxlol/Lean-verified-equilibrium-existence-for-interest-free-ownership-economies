# Stage 537: ChosenScale

File: [`formal/ChosenScale.lean`](../../formal/ChosenScale.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Choosing the share of savings spent on scale.

Stage 527's growth condition needs a rate `g > 1` with `g ≤ (1 − σ) β0 L` (savings side, falling in `σ`) and
`g ≤ 1 − dep + κ σ / (1 − σ)` (scale side, rising in `σ`). So the best rate the condition allows at `σ` is
`φ σ = min (A σ) (B σ)`.

(i) `balance_max`: for any falling `A` and rising `B`, a `σ*` with `A σ* = B σ*` maximises `min A B`.
(ii) `best_exists`: on `[0, σm]` with continuous `A`, `B`, some `σ*` maximises `min A B` (a corner or a balance point).
(iii) `A_anti`, `B_mono`, `AB_cont`: stage 527's two sides have these properties on `[0, σm]`, `σm < 1`.
(iv) `chosen_grow`: if at the chosen `σ*` the best rate exceeds one, stage 527's economy grows without bound.

Status: PROVED that a best `σ` exists and that it yields growth when its bound exceeds one. Firms in the model do not
choose `σ`; stage 540 (`ScaleVote`) lets owners vote on it. The bound is a sufficient condition, so the true growth-
maximising `σ` may differ.

Witness/NEGATIVE (fix pass): `best_exists_witness` applies `best_exists` by name to this stage's own sides
`A 4`, `B 0 4` on `[0, 1/2]` (`A_anti`, `B_mono`, `AB_cont` supply the hypotheses);
`best_exists_hσm_drop_NEGATIVE` drops `hσm` at `σm = -1/2` for the same sides, retaining antitonicity,
monotonicity and continuity — `Icc 0 (-1/2)` is empty, so no maximiser in it exists. Axiom audits for both added
(3 → 5). Limit: the witness is the existence leg (ii) only; `chosen_grow` and its growth conclusion are not
instantiated concretely here; label unchanged.
