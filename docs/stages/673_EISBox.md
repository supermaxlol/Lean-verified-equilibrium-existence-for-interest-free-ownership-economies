# Stage 673: the box condition for 669's saving functions (removes 672's last hypothesis)

Status: **PARTIAL**. The box exists. The market step assumes equilibrium existence and value uniqueness for every positive budget vector. Those inputs are supplied. Kappa is defined from supplied parameters. Its level is not pinned. Kappa level is OPEN.

File: [`formal/EISBox.lean`](../../formal/EISBox.lean). Axiom audits: 4 qualified `#print axioms` (`EISBox.box_exists`, `EISBox.eis_market`, `EISBox.eis_market_witness`, `EISBox.eis_market_hρ1_drop_NEGATIVE`); `evidence/axioms/EISBox.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first two, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

A household in stage 669 saves sav(m) = y·κ/(1+κ), where κ = (γ·m^ρ)^(1/(1−ρ)) and m is its certainty equivalent per unit spent.

- **(i) `sav_cont`, `sav_pos`, `sav_lt`.** sav is continuous for m > 0 and takes values in (0, y).
- **(ii) `box_exists`.** For any μ, Y > 0 there is lo ∈ (0, y] with lo ≤ sav(m) ≤ y for every m ∈ [μ/Y, μ/lo].
  - ψ > 1 (ρ > 0): saving rises with m, so lo = sav(μ/Y) works.
  - ψ < 1 (ρ < 0): saving falls with m. At m = μ/lo, κ = c·lo^β with β = −ρ/(1−ρ) ∈ (0, 1), so lo = min(y/2, (y·c/2)^(1/(1−β))) works.
- **(iii) `eis_market`.** This is stage 672's `market_step` with these saving functions and these lo. It needs no assumption on the saving functions. Existence (661/668) and uniqueness of values (662) at each positive budget vector remain as inputs, taken from those stages.

**Consequence:** with 669 and 672, the market step exists for every elasticity of intertemporal substitution. Each household holds its optimal plan, and its budget equals its own optimal saving at the equilibrium prices.

**Not claimed:** uniqueness of the step.


Limits (actual): `box_exists` assumes `y > 0`, `γ > 0`, `ρ < 1`, `μ > 0` and `Y > 0` and produces some `lo ∈ (0, y]`; `eis_market` additionally assumes, it does not prove, equilibrium existence (`hexist`) and equilibrium-value uniqueness (`hval`) at every positive budget vector, and `M k` continuous, homogeneous and monotone with `M k 1 > 0`. `κ` is defined from the supplied parameters `γ`, `ρ`, `m`; its level is not pinned by an equilibrium condition in this stage, and uniqueness of the step is not claimed.

## Witness and NEGATIVE

Added in this round (none was present), for the headline `eis_market`. `eis_market_witness`: one household and one issue (`Fin 1`), `M k z = z 0`, `y = γ = 1`, `ρ = 1 / 2`; equilibrium existence (`x = 1`, `q = B`) and value uniqueness at positive budgets are checked in the model lemmas, and the headline is applied by name. `eis_market_hρ1_drop_NEGATIVE`: same household, issue, `M`, `y` and `γ`, with `hM`, `hhom`, `hmono`, `hμ`, `hy`, `hγ`, `hexist` and `hval` retained, named hypothesis `hρ1` dropped via `ρ = 2`; then `sav 1 1 2 (1 / B) = B ^ 2 / (1 + B ^ 2)`, which no budget in `(0, 1]` equals, so no self-confirming step exists. The singleton model checks non-vacuity and the necessity of `ρ < 1`; it does not exercise competition between households or the `ρ < 0` branch of `box_exists`.
