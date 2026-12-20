# Stage 573: SmallIssuanceModel

Status: PROVED

File: [`formal/SmallIssuanceModel.lean`](../../formal/SmallIssuanceModel.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx; 1 linter warning, not errors).

Label: **proved**, under the assumptions below.

Uniqueness for small issuance, for the cohort system itself.

Stages 564, 565, 566, 570 give the abstract steps. Here they are put together for the map `Φ` of stage 570, in
class form: `m` patience classes, `B` positive and strictly increasing, initial weights `π ≥ 0` with positive
total, and multiplicities `n j ≥ 1` (so `w j = n j`).

(i) `zero_isFix`: a positive zero of `Φ (·, e)` solves stage 565's system for the household economy with
`n j` households in class `j`, each with weight `π j / n j` (households `Σ j : Fin m, Fin (n j)`).
(ii) `box_unif`: for `e ∈ [0,1]` every positive zero lies in one box `[m₀, M₀]^{N+1}` with `m₀ > 0`
(stage 565's bounds, made uniform in `e`: `M(e) ≤ M(1)` and `cl` is antitone in `M`).
(iii) `to_noiss`: at `e = 0` a positive zero is a solution of stage 364's no-issuance system, so it is unique
(stage 558–560, `unique_fix_general`).
(iv) `unique_small_issuance_model`: given one positive zero `ρ` at `e = 0`, there is `ē > 0` such that for
every `e ∈ [0, ē)` the system has at most one positive solution.

Witness/NEGATIVE backfill: `unique_small_issuance_model_witness` applies the headline at horizon `1`, one class, patience `1`, weight `2`, one household, `p = 2`, positive zero `![1, 1]`. `zero_isFix_NEGATIVE` drops at least one household per class (`hn`): `![1, 1]` is still a positive zero of the cohort map, but the empty household system has right-hand side `0` and is not solved. Limits: with one class the strict-ordering hypothesis `hBm` is vacuous, and the witness gives no explicit `ē` or positive-`e` solution (uniqueness only). The NEGATIVE targets the key lemma `zero_isFix`, not the headline uniqueness conclusion, whose failure without `hn` is not shown. Label unchanged: PROVED class form; household sorting/economy link stage 578.
