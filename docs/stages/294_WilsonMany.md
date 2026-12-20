# Stage 294: Wilson aggregation for n households

Status: PROVED

Scope check: Reading says linear sharing implies HARA, but Lean gives only a common cautiousness function; HARA is assumed in wilson_hara_all. The claims below are limited to what the Lean states.


Lean 4.35 + Mathlib. 6 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

## Setting
Any index type `I` of households with linear sharing rules `c_i = b_i Y + k_i` that are efficient (common marginal-utility ratio) over an open set `U` of aggregate outcomes.

## Results
- `wilson_converse_all`: every pair of households has equal risk tolerance at its share on `U`.
- `common_cautiousness`: there is a common cautiousness `C` for all households.
- `wilson_hara_all`: every pair has the same HARA cautiousness parameter.
- `tolerance_sum` (finite `I`, `Σ b_i = 1`): aggregate risk tolerance is the sum of the individual tolerances, which is the representative-agent identity.

## Reading
This is the n-household form of stage 290: linear sharing implies HARA with a common cautiousness, which is exactly when a representative agent exists.

## Limits
Smoothness and strict concavity are assumed as in stage 290. The result is local to `U`.

Four tests: `wilson_converse_all_witness` constructs two households with marginal utilities -2x and -x, derivatives -2 and -1, risk tolerances both -x, slopes 1/4 and 1/2, common value -Y/2, satisfying every hypothesis, then applies `wilson_converse_all`. `wilson_converse_all_NEGATIVE` drops the named efficiency hypothesis `hf` in the same model: household 1 instead has marginal utility -exp x and constant risk tolerance 1, cautiousness 0 against -1, so common cautiousness fails. Composition: stage 290 is inlined, not imported, so composition with earlier stages remains OPEN; inside the module the headline uses the inlined `wilson_converse`. Hollow: common cautiousness is derived, not supplied. No statement changed.
