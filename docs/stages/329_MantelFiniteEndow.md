# Stage 329: Finite Mantel with continuous utilities and endowments

Status: PARTIAL

Lean 4.35 + Mathlib. 33 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings. (The file reproduces stage 326 in full and adds 7 declarations.)

## Results
- `eu_continuous`, `eu_concave`, `eu_strictMono`: if `u` is continuous, concave and strictly monotone, so is the consumption utility `c ↦ u((c − e)/λ)` for any endowment `e` and scale `λ > 0`.
- `endow_transfer`: if `x` is the unique optimal trade on `{y | p·y ≤ 0}`, then `e + λx` is the unique optimal consumption on `{c | p·c ≤ p·e}`, and it spends exactly the endowment's value.
- `mantel_finite_endow`: take finitely many distinct, strictly positive, normalised prices and any `Z` satisfying Walras' law at them. There is a bound `M ≥ 0` such that, for every `λ > 0` and every endowment profile with all coordinates at least `λM`, the following hold. Each of the `|S|` consumers has a continuous, concave, strictly monotone utility over consumption. Each uniquely demands `e_i + λ x_i(p_k)` on their budget. All consumption is nonnegative. Aggregate excess demand equals `λ Z`.

## Reading
With `λ = 1` this is `Z` itself, for endowments of at least `M` in every good. For any floor `η > 0`, the choice `λ = η/(M+1)` admits every endowment of at least `η`, at the cost of rescaling `Z`. Stage 325 shows that rescaling cannot be avoided in general. This closes the stage 296 limit that consumers had zero-value endowments. It also brings the unique demand of stage 326 into the endowment setting.

## Limits
- Finite price sets only.
- The endowment bound `M` comes from the constructed trades. It is explicit but not small.

Four tests: `mantel_finite_endow_witness` constructs two goods, one price vector ![3/5, 4/5], excess demand ![4, -3] obeying Walras' law, satisfying every hypothesis, then applies `mantel_finite_endow`. `mantel_finite_endow_NEGATIVE` drops the named Walras hypothesis `hW` in the same model: excess demand ![1, 0] has value 3/5 at the price, and at scale 1 with every endowment coordinate equal to the bound `M` the aggregate and budget clauses contradict each other, so no utilities, trades and bound meet the conclusion. Composition: the module is Mathlib-only and reproduces stage 326 internally, so composition with earlier stages remains OPEN; inside the module `mantel_finite_endow` uses `mantel_finite_unique`, `endow_transfer` and the `eu_*` lemmas. Hollow: the utilities, trades and bound are constructed, not supplied. No statement changed.
