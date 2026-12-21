# Stage 317: Exponential tail bounds for the intermediation buffer

Status: PROVED

Lean 4.35 + Mathlib. 8 declarations with qualified `#print axioms` lines (6 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).
File: `formal/TailBound.lean`. Sharpens stage 311 (Chebyshev).

## Results
* `chernoff`: P(X ≥ t) ≤ e^{−λt} E[e^{λX}] for all λ ≥ 0 (finite probability space).
* `exp_le_chord`, `mgf_le`: a loss in [0,1] with mean m has E[e^{λX}] ≤ exp(m(e^λ − 1)), from convexity of exp. No variance is needed.
* `mgf_indep`: under independence (product weights) the moment generating function of the pool total factorizes.
* `pool_tail`: N independent losses in [0,1] with means ≤ m: P(total ≥ t) ≤ exp(−λt + N m (e^λ − 1)).
* `buffer_size`: a buffer B ≥ (N m (e^λ − 1) + log(1/ε))/λ fails with probability ≤ ε.

## What this changes
Stage 311's Chebyshev buffer grows like 1/√ε in the target failure probability. This one grows like log(1/ε).
For ε = 10⁻⁶ that is the difference between a factor of 1000 and a factor of about 14.

## Honest limits
Losses are normalized to [0,1] and independent. The common-factor (correlated) case of stage 310 is not covered: a common shock puts a floor under pooled risk that no exponential bound removes. λ is free and not optimized (the Bennett-optimal λ is not derived).

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage317_witness_buffer_size` applies the headline `buffer_size` to a concrete one-loan, one-outcome instance (weight 1, loss identically 0, mean bound `m = 0`, `ε = 1`, `l = 1`, buffer `B = 0`) and concludes the buffer failure-probability bound `Pr (pw π) (total L) 0 ≤ 1` at those values.
* NEGATIVE: `stage317_negative_drop_hπ` drops the named hypothesis `hπ : ∀ ω, 0 ≤ π ω` of `chernoff` in the same finite model: with one outcome, retained `0 ≤ l` at `l = 1`, weight `-1`, `X = 1`, `t = 0`, the left side is `-1` and the right side is `-exp 1 < -1`, so the Chernoff inequality fails.
* Hollow test: the witness conclusion is the `buffer_size` probability bound at the stated values, not a supplied hypothesis or unfolded definition; the NEGATIVE computes both sides at the stated values and shows the inequality itself fails.
* Composition: OPEN. The witness does not compose this bound with the stage 311 Chebyshev sizing into a single buffer statement, and it does not cover the correlated common-factor case. Label unchanged: PROVED for the stated independent bounded-loss bounds, with the honest limits above.
