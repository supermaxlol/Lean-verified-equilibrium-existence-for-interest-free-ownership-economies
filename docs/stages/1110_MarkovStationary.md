# Stage 1110: MarkovStationary (stationary laws for every finite Markov kernel)

File: [`formal/MarkovStationary.lean`](../../formal/MarkovStationary.lean) (5 audited declarations; imports `FixedPointTheorems.brouwer`, `InvariantLaws`). The witness/NEGATIVE backfill below is not compiled in this round and has no CI verdict in evidence.

Status: **PROVED**. Stationary law exists for every finite nonempty Markov kernel. Uniqueness and convergence are not claimed. Label note: the formal header states no explicit PROVED/PARTIAL label; this note's label is retained as before and not upgraded.

**Results.**

* `step_law`: one step under a Markov kernel keeps a probability law.
* `exists_stationary`: every Markov kernel on a finite non-empty state space has a stationary probability law, in the sense of Stage 1047's `Stationary`. This closes the existence gap named in Stage 1047.

* `no_stationary_without_rows_NEGATIVE` (NEGATIVE): without row sums equal to one, a non-negative kernel can have no stationary law.
* `exists_stationary_witness`: witness applying `exists_stationary` by name on `Fin 2` to the constant kernel `1 / 2`, whose rows sum to one; `exists_stationary_NEGATIVE_dropping_hP1` (NEGATIVE) is the same two-state constant-kernel model at `1 / 4`, dropping the single named hypothesis `hP1` (row sums equal to one): stationarity would put mass `1 / 4` on each state, so no stationary law exists. Backfill pair not compiled in this round; no CI verdict in evidence.

**Built on.** Stage 1047 (`InvariantLaws.Stationary`), Stage 885 (the Brouwer simplex argument of `GrantSaving.stationary_exists`), and the fixed-point library already in the build.


## Not claimed

Uniqueness or convergence. Both fail for some kernels, such as the alternating chain of Stage 1041 (`no_convergence_flip`). Rates of convergence.
