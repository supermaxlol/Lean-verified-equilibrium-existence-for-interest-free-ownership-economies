# Stage 564: SmallIssuance

Status: PROVED

File: [`formal/SmallIssuance.lean`](../../formal/SmallIssuance.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx; 3 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Uniqueness survives small issuance.

Gap B asks for path uniqueness with issuance (`g > 0`) and households of different patience. Stage 397 proves
uniqueness without issuance (`e = 0`) for any patience. The paper extends this to small issuance by a
perturbation argument. Here its general steps are machine-checked, for any equilibrium system `Φ (x, e) = 0` with `x`
the path and `e ≥ 0` the issuance level:

(i) `local_unique`: if `Φ` is strictly differentiable at `(ρ, 0)` and its derivative in `x` is bounded below
    (`c ‖v‖ ≤ ‖Φ' (v, 0)‖`, i.e. the linearised system has only the zero solution), then near `(ρ, 0)` two solutions
    with the same `e` coincide.
(ii) `small_unique`: if moreover `Φ` is continuous, all solutions with `e ∈ [0, 1]` lie in a fixed compact set, and
     `ρ` is the only solution at `e = 0`, then there is `ē > 0` such that the solution is unique for every `e < ē`.
(iii) `gronwall`: the discrete Gronwall bound used to build the compact set (`y t ≤ 1 + A ∑_{j<t} y j` implies
      `y t ≤ (1 + A)^t`).

Status: (i)–(iii) PROVED. The model-specific inputs are later stages: the box (565 `lower_box`, 569 `box`),
the reduction of stage 364 to the cohort form (568–569) and the derivative with its lower bound (566, 570). Not yet
done: the household-to-class merge and a version of (ii) on the open positive region (Lean's `x/0 = 0` makes the
model map discontinuous where a tail vanishes). The threshold `ē` is not computed, and the general issuance case (all
`e`) is untouched.
