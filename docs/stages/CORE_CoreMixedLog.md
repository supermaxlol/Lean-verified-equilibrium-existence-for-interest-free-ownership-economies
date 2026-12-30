# Curvature exactly one beside below and above log, finite and with no last date

Module: `formal/CoreMixedLog.lean`. Label: **PARTIAL** in the named respects below. Author: Shehzad Ahmed.

`CoreBelowLogAble` proves the finite band and the complete loop when every curvature is positive and not one, a household may not work, and `PatientOrWork` pays with no last date. This module adds curvature exactly one, where utility is `log`, through `uAny` of `CoreLateMeals`. It does not delete `σ j ≠ 1` from the old route: `crraUtility 1 x = 0` for every `x`, so that route at one is hollow (`crra_one_hollow_NEGATIVE`). Log is a new branch, not a deleted hypothesis.

The finite band perturbs log households from above inside one envelope band and takes a diagonal limit. The consumption floor near log is uniform on `[1, 2]`, paid by utility comparison against the safe rival, not by the above-log cap `1 / (σ - 1)`, which blows up as `σ` falls to one.

## Main results

- `VoteBaseAny`, `VHypTAny`, `VoteEqAny`: the standing conditions and the finite vote equilibrium with `0 < σ j` only, log at one. Where no curvature is one it is the old equilibrium (`voteEqAny_iff`).
- `bandsAny_of_voteBaseAny`: one band serves every nonempty finite tree at mixed curvature with log allowed, a household may not work. No patience condition is spent on a finite tree.
- `patient_automatic_le`: at `σ j ≤ 1` patience is automatic, log included, where it reads `β j < 1`.
- `mixed_log_in_band`, `loop_mixed_log`: no last date and the complete loop at mixed curvature with log allowed, under `PatientOrWork` and the named `InfOK`.
- `witness_mixed_log_owner`: the yearly town, household `0` works at curvature `1 / 2` with no claims, household `1` does not work at curvature one, log, with all the claims. It shows below log beside log in one economy, not below, log and above in one economy; that is the general theorem, not this witness.
- `crra_one_hollow_NEGATIVE`: deleting `σ j ≠ 1` without the log branch proves nothing at one.

## Scope boundaries

- PARTIAL: the consumption floor inside `NodeBoundsM` remains worker-conditional and below-log-conditional. Positive consumption of a non-worker and of a log household is proved in the equilibrium, not recorded as a pinned formula in the bounds.
- The bands quantify over nonempty trees only; the empty tree is excluded, not proved.
- `InfOK` is supplied and named with no last date, as in `loop_mixed`. Uniqueness, long-run ownership shares and the choice of levy rule are not claimed. Each ballot changes one node's split or investment share at given later returns.
