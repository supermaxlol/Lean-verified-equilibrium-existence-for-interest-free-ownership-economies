# Stage 695 — ReactivePlan

Status: PARTIAL

File: [`formal/ReactivePlan.lean`](../../formal/ReactivePlan.lean). Axiom audits: 4 qualified `#print axioms` (`ReactivePlan.scale_val`, `ReactivePlan.best_scale`, `ReactivePlan.scale_val_witness`, `ReactivePlan.scale_val_hG_drop_NEGATIVE`); `evidence/axioms/ReactivePlan.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Environments that react to the household's own plan (677 open item; conceptual basis: the feedback-sufficiency result in the cybernetics repository, not imported).

## Results
1. `Pol`: policies choose a rate κ and shares θ given the environment e and wealth W; the environment moves by T(e, κ, θ, s).
2. `scale_val`: if the reaction T depends on the plan but not on wealth size, rescaling wealth by t rescales value by t^ρ.
3. `best_scale`: optimal policies rescale, so the optimal rate and shares do not depend on wealth.
4. The atomistic case (environment unaffected by the household) is 694.

## Not claimed / OPEN
- Reactions that depend on wealth size (a large household moving prices) — OPEN.
- A closed form for the value coefficient C(n, e) — OPEN.

## Update 2026-12-02
No closed form is expected for the value coefficient under general or persistent reaction. It solves a nonlinear
finite fixed-point system. The answer is the characterisation already proved: the exact `Σ_{k≤n} a^k` when reaction
is linear on constants (719/733 `Bm_exact`), the bounds `Σ alo^k ≤ B_n ≤ Σ ahi^k` (733), and the limit as the unique
fixed point (741). Labelled "no closed form expected", not OPEN.

Limits (actual): `scale_val`/`best_scale` assume `hρ0 : ρ ≠ 0`, `hβ : 0 < β`, homogeneity `hG` and positivity `hGpos` of each `G e`, and feasibility of the policy; the reaction `T` sees only the consumption rate and portfolio shares, not wealth size, and policies spend all wealth (`c + q·z = W` in rate/share form). Reactions depending on wealth size and a closed form for `C(n, e)` are not proved in this file. The file header label is PARTIAL and this note already said PARTIAL; they agree.

## Witness and NEGATIVE

`scale_val_witness`: one asset/state/environment, `ρ = -1`, `β = 1`, `G e v = v 0`, payoffs/prices identically `1`, constant transition, policy rate `1 / 2` with shares `fun _ => 1`, rescaling factor `t = 2`; `scale_val` applied by name. `scale_val_hG_drop_NEGATIVE`: same model, policy and factor with `G e v = v 0 + 1`; `hρ0`, `hβ`, `hGpos` retained, `hG` dropped (at `v = fun _ => 1`, `t = 2` homogeneity reads `3 = 4`), and the conclusion fails at `n = 1`, `e = 0`, `W = 1`: scaled value `-3 / 2` against `2 ^ (-1) * (-8 / 3) = -4 / 3`.
