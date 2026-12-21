# Stage 577: MixedEquilibrium

Status: PROVED

File: [`formal/MixedEquilibrium.lean`](../../formal/MixedEquilibrium.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 3 clean audits, no sorryAx; 4 linter warnings, not errors).

Label: **proved**, under the assumptions below.

Equilibrium when households differ in risk aversion, every `γ_i ≥ 1`
(log and CRRA households trading in the same event tree).

Each household `i` has CRRA coefficient `g i ≥ 1`. A household with `g i = 1` gets stage 574's
`logCap E` (log up to `E`). A household with `g i > 1` gets stage 574's `crra (g i)`, which is
exactly its CRRA utility. Stage 575 gives an equilibrium for these utilities.

`lift` is stage 576's argument stated once for any concave objective `w` that agrees with the
household's `Util` on `(0, E]`. If the equilibrium plan stays below `E` and is optimal for the
`Util`, it is also optimal for `w`. Suppose a rival plan were strictly `w`-better. A small step
toward it keeps consumption below `E`, where the two objectives agree. Concavity of `w` makes
that step strictly better, which contradicts optimality for the `Util`.

## Witness and NEGATIVE

Witness: `mixed_equilibrium_exists_witness`.
It uses the stage 575 witness economy.
Risk aversion is `1` for household `0` and `2` for household `1`.
Every headline hypothesis is checked. The headline is then applied.

NEGATIVE: `mixed_equilibrium_exists_NEGATIVE`.
The same economy has endowment `0` everywhere.
This drops the endowment positivity hypothesis `he`.
Positive consumption cannot sum to zero endowment.
So the headline conclusion fails.

Limits: the witness covers only `γ ∈ {1, 2}` in that one economy (two nodes, one asset traded at the root, constant weights/endowments); no explicit prices or portfolios are exhibited. Label unchanged: PROVED for every `γ_i ≥ 1` as stated.
