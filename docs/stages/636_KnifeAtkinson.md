# Stage 636 — KnifeAtkinson

Status: PARTIAL (aligned to the `formal/KnifeAtkinson.lean` file header, which says PROVED ON PAPER given 634/635 with the Lean draft compiled; this note previously said PROVED — label mismatch flagged)

File: [`formal/KnifeAtkinson.lean`](../../formal/KnifeAtkinson.lean). Axiom audits: 5 qualified `#print axioms` (`KnifeAtkinson.null_A`, `KnifeAtkinson.recurrent`, `KnifeAtkinson.path_dichotomy`, `KnifeAtkinson.recurrent_witness`, `KnifeAtkinson.recurrent_h0_drop_NEGATIVE`); `evidence/axioms/KnifeAtkinson.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Claim.** Atkinson's recurrence theorem: f ergodic on a probability space, φ integrable with ∫φ = 0 ⇒ a.s., for every δ > 0, |∑_{k<n} φ(f^k x)| < δ infinitely often. No independence.
Path form: stationary ergodic integrable returns recur to every window a.s. IFF mean zero (`path_dichotomy`, with 635 `path_escape`).
**Proof.** A_ε = never-return-within-ε set. Positions at visits to A_ε are ε-separated; Birkhoff (634/635) gives > aN/2 visits before N while S_k = o(N) confines them to width 2C + aεN/4, which holds at most 2C/ε + aN/4 + 1 separated points ⇒ μ(A_ε) = 0. Chain returns with tolerances δ/2^{k+1} ⇒ returns to (−δ, δ) at arbitrarily late times.
This closes dependent recurrence (Atkinson).

Limits (actual): `recurrent` assumes `f` ergodic for a probability `μ` (`hf`), `φ` measurable (`hφm`) and integrable (`hφ`) with mean exactly zero (`h0`); `path_dichotomy` assumes a shift-ergodic probability law on paths with integrable first coordinate. Nonzero mean is the escape side, not recurrence.

## Witness and NEGATIVE

`recurrent_witness`: `α = Fin 2`, `μ = dirac 0`, `f = id` (ergodicity checked in the proof), `φ = ![0, 1]` with mean `φ 0 = 0`; `recurrent` applied by name. `recurrent_h0_drop_NEGATIVE`: same space, measure and map with `φ = fun _ => 1`; `hf`, `hφm`, `hφ` retained, `h0` dropped (mean `1`), and `S_n = n` so recurrence within `1/2` after time `1` fails. The witness is a dirac toy model: it does not exhibit nontrivial dependence, which remains as proved in the headline itself.
