# Stage 322: Pooling a finite number of correlated risks

Status: PROVED

Lean 4.35 + Mathlib. 14 declarations with qualified `#print axioms` lines (12 previously audited, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; the 2 witness/NEGATIVE declarations below are drafted and pending CI verification).
File: `formal/CorrelatedPooling.lean`. The finite-N companion to stage 310.

## Results
* `var_tot`: the variance of the pool total is the sum of all pairwise covariances.
* `var_equi`, `avg_formula`: with variance v and pairwise covariance c, Var(total) = Nv + N(N − 1)c. Per member that is c + (v − c)/N.
* `corr_lower`: c ≥ −v/(N − 1).
* `chebyshev`, `pool_tail_avg`: P(pool loss deviates by ≥ b per member) ≤ (c + (v − c)/N)/b².
* `floor_le`, `avg_antitone`, `n_needed`: the bound falls with N but never below c/b². N ≥ (v − c)/δ members bring it within δ/b² of that floor.

## Honest limits
Equicorrelation is assumed. The bounds are Chebyshev bounds; the independent case has exponential bounds (stage 317). The floor here is on variance and on this bound. The common-factor tail floor itself is stage 310's.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage322_witness_pool_tail` applies the headlines `var_equi` and `pool_tail_avg` to a concrete two-member, two-outcome instance (weights `![1/2, 1/2]`, both losses `![1, -1]`, so `v = c = 1`) and concludes pool variance `4` and the per-member tail bound `Pr(|total − mean| ≥ 4) ≤ 1/4` at `b = 2`.
* NEGATIVE: `stage322_negative_drop_hπ` drops the named hypothesis `hπ : ∀ ω, 0 ≤ π ω` of `corr_lower` in the same equicorrelated model (two members, one outcome, weight `−1`, losses constantly `1`, so `v = c = −4` and `1 < N = 2`): the retained hypotheses hold but the conclusion `4 ≤ −4` fails, so nonnegative weights are necessary.
* Hollow test: the witness conclusions are the variance value and the tail bound themselves, not supplied hypotheses, structure fields, or unfolded definitions; the NEGATIVE conclusion is a genuine failure of the correlation lower bound, not a restated assumption.
* Composition: OPEN. The witness composes `var_equi` with `pool_tail_avg` on one instance, but it is not composed with `floor_le`/`n_needed` into a pool-sizing guarantee, nor with the stage 310 common-factor limit. Label unchanged: PROVED, with the honest limits above.
