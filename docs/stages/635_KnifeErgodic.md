# Stage 635 — KnifeErgodic

Status: PARTIAL (aligned to the `formal/KnifeErgodic.lean` file header, which says PROVED ON PAPER (given 634) with the Lean draft compiled in the library; this note previously said PROVED — label mismatch flagged)

File: [`formal/KnifeErgodic.lean`](../../formal/KnifeErgodic.lean). Axiom audits: 5 qualified `#print axioms` (`KnifeErgodic.ergodic_average`, `KnifeErgodic.path_lln`, `KnifeErgodic.path_escape`, `KnifeErgodic.ergodic_average_witness`, `KnifeErgodic.ergodic_average_hf_drop_NEGATIVE`); `evidence/axioms/KnifeErgodic.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first three, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claims.** (i) Ergodic f: time averages → ∫φ a.s. (ii) Path space with shift, any shift-ergodic law with integrable first coordinate: (1/n)∑ x_i → mean a.s. — LLN for stationary ergodic, DEPENDENT returns. (iii) Nonzero mean ⇒ |∑ x_i| → ∞ a.s. (dependent analogue of 630 `escape`).
**Proof.** 634; the invariant conditional expectation is f-invariant, hence a.e. constant (Mathlib `PreErgodic.ae_eq_const_of_ae_eq_comp`), constant = ∫φ by `integral_condExp`.
Mean-zero dependent recurrence (Atkinson's theorem) was OPEN at this stage; stage 636 (`KnifeAtkinson`) proves it.

Limits (actual): `ergodic_average` assumes `hf : Ergodic f μ` on a probability space and `hφ : Integrable φ μ`, and rests on 634's ported Birkhoff theorem; `path_lln`/`path_escape` assume a shift-ergodic law on path space with integrable first coordinate. Merely measure-preserving (non-ergodic) `f` gives only 634's conditional-expectation limit, not the constant `∫φ`; mean-zero dependent recurrence is not proved in this stage (636).

## Witness and NEGATIVE

Added in this round (none was present), for the headline `ergodic_average`. `ergodic_average_witness`: `Bool` with Dirac measure at `true`, `f = id` (ergodic for this measure, checked in the proof), `φ = fun b => if b then 0 else 1`; headline applied by name, averages tend to `∫φ` a.s. `ergodic_average_hf_drop_NEGATIVE`: same space, measure and `φ`, but `f = fun _ => false`; `hφ` retained, named hypothesis `hf` dropped (`f` is not measure-preserving, hence not ergodic), and the conclusion fails at `true`: averages are `(n-1)/n ≥ 1/2` for `n ≥ 2` while `∫φ = 0`. The models are two-point/Dirac and do not instantiate `path_lln`/`path_escape` on path space; they check non-vacuity of `ergodic_average` and the necessity of ergodicity.
