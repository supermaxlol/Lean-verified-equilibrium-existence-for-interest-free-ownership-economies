# Stage 769 — CRRAVerification: Verification theorem for the CRRA saver

Status: PROVED

File: [`formal/CRRAVerification.lean`](../../formal/CRRAVerification.lean). Status: **compiled** (fresh build of the release in CI: 0 errors, 5 audited declarations using only `propext`, `Classical.choice` and `Quot.sound`, no sorryAx).

Lean module: `CRRAVerification` (imports `CRRAValueIteration`). Addresses the open item of Stage 768
("that `v*` equals the supremum over all saving plans").

## Statement

Setting of 768: wealth `W > 0`, saved fraction `s ∈ (0,1)`, next wealth `ρ_j R s W` with probability
`p_j`, utility `c^{1−γ}/(1−γ)`, `γ > 0`, `γ ≠ 1`, `κ = β R^{1−γ} Σ p_j ρ_j^{1−γ} < 1`,
`v*(W) = A* W^{1−γ}/(1−γ)`. A plan `σ` chooses `σ(h) ∈ (0,1)` after every finite shock history `h`.

* `split`: `n`-period value with terminal value `v` = `n`-period utility + discounted expected `v`.
* `val_le`: for every plan, horizon and `W > 0`, `n`-period utility plus `βⁿ E v*(W_n)` is `≤ v*(W)`.
* `util_le` (`γ < 1`): every plan's `n`-period utility is `≤ v*(W)`.
* `limit_le` (any `γ`): if `βⁿ E v*(W_n) → 0` (transversality) and the plan's utility converges to
  `L`, then `L ≤ v*(W)`.
* `greedy_attains`: the stationary plan `s* = a/(1+a)`, `a = (κA*)^{1/γ}`, has utility
  `A*(1 − qⁿ) W^{1−γ}/(1−γ)` with `q = κ s*^{1−γ} ∈ (0,1)`, which converges to `v*(W)`.

## Proof

`val_le` is induction on `n`: one step of the plan is at most the Bellman objective at `v*`, which
768 (`T_hom`, `next_Astar`) bounds by `v*`. For `γ < 1`, `v* ≥ 0` so the tail is nonnegative. For the
greedy plan, homogeneity gives coefficients `c_{n+1} = (1−s*)^{1−γ} + q c_n`, `c_0 = 0`; the equality
case of 768's `attain` gives `(1−s*)^{1−γ} + q A* = A*`, so `c_n = A* − qⁿA*` and `q < 1`.

## Limits

For `γ > 1`, plans whose discounted terminal value does not vanish are not covered (finite truncations
of such plans can exceed `v*`, since they omit the negative future utility). Finitely many shocks
(Stage 770 treats continuous shocks for the Bellman part only).

## Status

PROVED. `CRRAVerification.lean` compiles clean on 2026-12-03 (laptop and GitHub CI agree): 0 errors, 5 audited declarations, standard axioms only, no `sorryAx`.

## Witness / NEGATIVE backfill (check-first, this round)
No witness/NEGATIVE pair was present in
`formal/CRRAVerification.lean`; added
`CRRAVerification.util_le_witness` (one shock state, `p = ρ = R = 1`,
`γ = 1/2`, `β = 1/4` so `κ = 1/4`, constant plan `σ = 1/2`,
`n = 1`, `W = 1`; `util_le` applied by name) and
`CRRAVerification.util_without_gamma_lt_one_NEGATIVE` (same model
with `γ = 2`, dropping the named hypothesis `hγ1 : γ < 1` of
`util_le`, `Hyp`/`σ`/`n`/`W` retained; one-period utility `-2`
exceeds `vstar 1 = -4` since `Astar 2 (1/4) = 4`), each with a
qualified `#print axioms`. **Label mismatch flagged:** this note said
PROVED while the module header said `Status: draft.`; the header has
been aligned to `Status: PROVED.` so header and note agree (the
note's compiled/audit evidence above is for the pre-existing
declarations; `γ > 1` plans violating transversality and infinitely
many shocks remain as stated in Limits above). Honest status of this
round: the additions are **not compiled** (no local compile run) and
the new axiom audits are **not in evidence** until a compile/CI
verdict covers them.
