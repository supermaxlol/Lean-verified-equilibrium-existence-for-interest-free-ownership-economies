# Stage 592: KnifeWander

Status: PROVED

File: [`formal/KnifeWander.lean`](../../formal/KnifeWander.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 7 clean audits, no sorryAx; 6 linter warnings, not errors).

Label: **proved**, under the assumptions below.

**At the knife edge the log wealth ratio leaves every bounded band, path by path.** Periods are mutually
independent (`iIndepFun`) and identically distributed on a finite state space; `f` is the one-period log
wealth ratio.

(i) `block_prob`: K consecutive periods all in state s have probability p^K.
(ii) `no_block_prob`: no such block among the first N disjoint blocks has probability (1 − p^K)^N
     (the past before date NK and block N use disjoint periods, `indep_iSup_of_disjoint`).
(iii) `band_sub`: a path staying in [−B, B] has no such block once K|f(s)| > 2B.
(iv) `band_null`, `ae_unbounded`: if some state s with f(s) ≠ 0 has positive probability, then almost surely
     sup_n |log wealth ratio after n periods| = ∞.

This strengthens stage 563 (spread grows in mean square) to a path-by-path statement: the knife-edge ratio
does not settle and is not confined to any bounded range on almost every path. It needs neither the
mean-zero condition nor a central limit theorem.

Still OPEN: recurrence (returning to the start infinitely often, so that both households keep coming back),
and whether both the upper and lower sides are visited. These need Chung–Fuchs or the central limit theorem.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 628, 633: recurrence beyond finitely many states.
- Nothing in this note stays OPEN.
