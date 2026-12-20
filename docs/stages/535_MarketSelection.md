# Stage 535: MarketSelection

Status: PROVED

File: [`formal/MarketSelection.lean`](../../formal/MarketSelection.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 5 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Which beliefs gain wealth.

In stage 528's log-utility market, wealth shares move by belief divided by the wealth-weighted belief. Let `q` be the
true probabilities of states.

(i) `ratio_step`: the wealth ratio of two households changes by the ratio of their beliefs in the realised state.
(ii) `log_ratio_step`: so the log wealth ratio changes by `log π h s − log π k s`.
(iii) `kl_nonneg`: Gibbs' inequality, `KL(q‖π) ≥ 0` for probability vectors.
(iv) `drift_eq_kl`: the expected change of the log ratio under `q` is `KL(q‖π k) − KL(q‖π h)`.
(v) `accurate_gains`: if `h` holds the true belief, the expected change is `KL(q‖π k) ≥ 0`, and strictly positive
    when `π k ≠ q`.

Status: (i)–(v) PROVED (algebra and expectation in one period). The almost-sure version (the accurate household's share
tends to one, states i.i.d.) is stage 545 (`SelectionAS`), via Mathlib's strong law. Nothing here says
which beliefs are morally or legally better; "accurate" means close to `q` in KL.

Four tests: `accurate_gains_witness` constructs true probabilities `(1/2,1/2)`, household `0` holding the true belief and household `1` believing `(1/4,3/4)`, then applies `accurate_gains`. `accurate_gains_NEGATIVE` drops the named hypothesis `htrue` by swapping the households: the expected log-ratio change is strictly negative. Composition: OPEN for the headline — `accurate_gains` is proved from this module's own `kl_nonneg`/`drift_eq_kl`; stage 528's `BeliefGrowth` definitions are imported for `ratio_step`, but no earlier stage theorem is used in the headline proof. Hollow: the gain is the KL gap, derived rather than supplied.
