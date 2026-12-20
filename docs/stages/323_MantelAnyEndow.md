# Stage 323: Mantel for any endowments bounded away from zero

Status: PARTIAL

Lean 4.35 + Mathlib. 18 declarations with qualified `#print axioms` lines (16 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).
File: `formal/MantelAnyEndow.lean`. Stage 312's development plus a new section.

## Result
`mantel_any_endow`: fix any floor η > 0, however small. Then for every continuous Z satisfying Walras's law on a compact price set bounded away from the boundary, there is λ > 0 with the following property. For every endowment profile with all entries ≥ η, λZ is the aggregate excess demand of an economy in which:
* consumption is nonnegative;
* every consumer exhausts the budget p·c = p·e_k;
* every consumer's demand is the unique maximizer of a utility on the budget set.

## What changed from stage 312
Stage 312 needed endowments above a bound M that depended on Z. This stage takes the endowments as given and rescales Z instead. Rescaling by λ > 0 keeps the zeros of Z, so the equilibrium prices are exactly the same. The result is: any equilibrium set, with any strictly positive endowments.

## Honest limits
The realized excess demand is λZ, not Z itself. For a fixed small η, λ = η/(M + 1) can be small. Endowments must be bounded away from zero. Utilities are upper semicontinuous (stage 316); they are not shown to be continuous.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage323_witness_mantel_any_endow` applies the headline `mantel_any_endow` to a concrete one-good instance (zero excess demand, singleton price set containing the constant price `1`, `ε = 1`, endowment floor `η = 1`) and concludes existence of `A` and `λ > 0` with aggregate excess demand `λZ`, nonnegative budget-exhausting consumption, and unique utility maximizers for every endowment profile bounded below by `1`.
* NEGATIVE: `stage323_negative_drop_hW` drops the named hypothesis `hW : ∑ s, p s * Z p s = 0` (Walras' law) of `decomposition`, the aggregate identity underlying `mantel_any_endow`, in the same one-good model (normalised price `p = 1`, constant excess demand `Z = 1`): the retained normalisation holds, Walras' law fails, and the trades sum to `0 ≠ 1`, so Walras' law is necessary.
* Hollow test: the witness conclusion is the existential `A, λ > 0` package with its four properties, not a supplied hypothesis, structure field, or unfolded definition; the NEGATIVE conclusion is a genuine failure of the decomposition identity, not a restated assumption.
* Composition: OPEN. The witness is not composed with stage 325's scale bound (a different module; this file imports only Mathlib) to show the `λ` produced here respects that bound, and the NEGATIVE shows necessity of Walras' law for `decomposition`, not directly for `mantel_any_endow` itself. Label unchanged: PARTIAL, with the honest limits above.
