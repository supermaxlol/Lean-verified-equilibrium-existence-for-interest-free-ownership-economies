# Stage 295: boundary allocations for log and CRRA with p < 0

Status: PARTIAL

Lean 4.35 + Mathlib. 6 audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings.

## Setting
Lean's `Real.log 0` and `0 ^ p` are finite junk values. Utility is therefore extended into `EReal`: `ext u π c = Σ π s u(c s)` if every `c s > 0`, and `⊥` otherwise.

## Results
- `log_blowup`: for every `M`, `log c < -M` once `c < exp(-M)`.
- `crra_neg_blowup`: for `p < 0` and every `M`, `c^p/p < -M` once `c ≤ K^(1/p)`.
- `ext_optimum_interior`: for any felicity, an optimum of the extended utility over non-negative affordable bundles is strictly positive in every state.
- `log_optimum`: with log felicity the optimum exists and equals `c s = π s W / q s`.

## Reading
"Utility at zero is −∞" is now a formal statement: `⊥` is the value, and the blow-up lemmas show it is the limit of the real felicity. Boundary bundles are never optimal, so earlier interior results cover every optimum.

## Limits
- Existence of the optimum is proved in closed form for log only. For `p < 0` the stage shows interiority of any optimum; existence in closed form is stage 298.
- The blow-up lemmas justify `⊥` but do not prove continuity of `ext` in EReal's topology.

Four tests: `log_optimum_witness` constructs two states, probabilities ![1/2, 1/2], prices ![1, 2], wealth 2, satisfying every hypothesis, then applies `log_optimum`. `log_optimum_NEGATIVE` drops the named hypothesis `hπ` of strictly positive probabilities in the same model: probabilities ![0, 1] still sum to one, but the closed-form bundle consumes 0 in state 0, so the interiority leg fails. Composition: the module is Mathlib-only and does not import stages 291 or 293, so composition with earlier stages remains OPEN. Hollow: optimality is derived in closed form, not supplied; existence for p < 0 remains stage 298, so PARTIAL stands. No statement changed.
