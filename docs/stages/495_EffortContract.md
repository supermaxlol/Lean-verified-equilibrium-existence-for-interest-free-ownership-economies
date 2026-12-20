# Stage 495: EffortContract

Status: PROVED

File: [`formal/EffortContract.lean`](../../formal/EffortContract.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 8 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Managers' effort and their pay inside the ownership equilibrium.

Project `j` is run by one manager per unit of capacity. Effort `e ≥ 0` scales the unit's payoff to
`e · r s j`, costs the manager `κ_j e²/2`, and is not contractible. The manager is risk neutral with
expected unit payoff `m_j > 0` at unit effort, and is paid the share `σ_j ∈ [0,1]` of the unit's
payoff (so never owes money). Owners receive the rest.

(i) `effort_optimal`: the manager's unique best effort is `σ_j m_j / κ_j`; with zero share it is zero.
(ii) `manager_gets`: the manager's gain is `(σ_j m_j)² / (2 κ_j) ≥ 0`, so participation is voluntary.
(iii) `owner_payoff_le`, `owners_unanimous`: the owner payoff is at most its value at `σ = 1/2`, in
      every state. Hence every owner, whatever its beliefs, portfolio or utility increasing in wealth,
      ranks `σ = 1/2` first: no vote among owners is contested.
(iv) `first_best_gap`: effort at `σ = 1/2` is half the effort that maximises expected unit surplus.
(v) `effort_equilibrium`: with that contract the stage-490 equilibrium exists, with each manager
    choosing effort optimally; households' state wealth, every capacity and the prices of financed
    projects are unique.

Limits: effort multiplies every state's payoff, so it does not change risk; the manager is risk
neutral and outside the household sector, and its pay is outside the household accounts; one
manager per unit, no team production or monitoring.

## Witness/NEGATIVE backfill
- `effort_equilibrium_witness`: one state/project/household, `θ = K = κ = m = ![1]`, `c = ![0]`, `r = ![![1]]`, savings `![1]`, beliefs `![1]`; all hypotheses checked and `effort_equilibrium` applied.
- `effort_equilibrium_NEGATIVE`: same model, named hypothesis `hm` (`0 < m j`) dropped at `m = ![-1]` (all other hypotheses retained); owners' payoff at the half share is `m/(4κ) * r = -1/4`, so nonnegative holdings give state wealth `W ≤ 0`, contradicting the `Kelly` requirement `0 < W` in any `SelEq` — no such equilibrium exists.
- Composition: `effort_equilibrium` itself composes `pay_half` with stage-490 `sel_exists`/`sel_unique`. Team production/monitoring and risk-changing effort remain outside the stage, as above.
