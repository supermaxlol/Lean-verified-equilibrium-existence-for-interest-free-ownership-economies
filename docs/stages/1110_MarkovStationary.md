# Stage 1110: MarkovStationary (stationary laws for every finite Markov kernel)

File: [`formal/MarkovStationary.lean`](../../formal/MarkovStationary.lean) (3 audited declarations; imports `FixedPointTheorems.brouwer`, `InvariantLaws`). Status: **compiled** (0 errors, 0 warnings, standard axioms only, no sorryAx).

Status: **PROVED**. Stationary law exists for every finite nonempty Markov kernel. Uniqueness and convergence are not claimed.

**Results.**

* `step_law`: one step under a Markov kernel keeps a probability law.
* `exists_stationary`: every Markov kernel on a finite non-empty state space has a stationary probability law, in the sense of Stage 1047's `Stationary`. This closes the existence gap named in Stage 1047.

* `no_stationary_without_rows_NEGATIVE` (NEGATIVE): without row sums equal to one, a non-negative kernel can have no stationary law.

**Built on.** Stage 1047 (`InvariantLaws.Stationary`), Stage 885 (the Brouwer simplex argument of `GrantSaving.stationary_exists`), and the fixed-point library already in the build.


## Not claimed

Uniqueness or convergence. Both fail for some kernels, such as the alternating chain of Stage 1041 (`no_convergence_flip`). Rates of convergence.
