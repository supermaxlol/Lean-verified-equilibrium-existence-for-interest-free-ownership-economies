# Mixed curvature across log, finite and with no last date: a household that does not work

Module: `formal/CoreBelowLogAble.lean`. Label: **PARTIAL** in the named respects below. Author: Shehzad Ahmed.

`CoreBelowLog` proves the finite vote equilibrium below log when every household works. This module removes everybody working: a household may have no labour, `ℓ j = 0`, provided it starts with some claims, `0 < x0 j`, the `able` field `VoteBaseA` already carries. The route gives every household a small equal part of labour, takes the all-working held equilibrium there, and lets that part go to zero along a diagonal subsequence. Positive consumption in the limit is paid by one uniform floor, `mix_floorA`, against the carry rival whose consumption floor `lowAble` is positive exactly by `able`: a worker is paid by the labour term, a non-worker by carried starting claims.

The second half mixes curvatures on both sides of one (`σ j ≠ 1` throughout) and removes the last date. Below log patience is automatic (`patient_automatic_below`); above log `PatientOrWork` is a real condition, spent only with no last date.

## Main results

- `held_ableA`, `vote_equilibrium_on_treeA_able`, `bandsA_able_of_voteBaseA`: finite held vote equilibrium and one band for every nonempty finite tree below log, with no everybody-working hypothesis.
- `held_mixed_able`, `bandsM_of_voteBaseA`: the same at mixed curvature on both sides of one.
- `mixed_in_band`, `loop_mixed`: vote equilibrium with no last date and the complete loop at mixed curvature, a household may not work where patience pays.
- `witness_yearly_owner_half`, `witness_mixed_owner`: yearly-town witnesses applying the bands and the loop by name, a non-working household holding all the claims.
- `no_able_no_floor_NEGATIVE`: dropping `able` at a household, the rival floor is exactly zero. Positivity is paid by labour or by starting claims, not by utility alone.
- `patient_fails_above_NEGATIVE`: above log patience can fail, so `PatientOrWork` is not dropped.

## Scope boundaries

- PARTIAL: the consumption floor inside `NodeBoundsA` and `NodeBoundsM` remains worker-conditional and below-log-conditional. Positive consumption of a non-worker is proved in the equilibrium, not recorded as a pinned formula in the bounds.
- The bands quantify over nonempty trees only; the empty tree is excluded, not proved.
- Curvature exactly one is not in this route; log is `CoreMixedLog`. Uniqueness, long-run ownership shares and the choice of levy rule are not claimed. Each ballot changes one node's split or investment share at given later returns.
