# Stage 649: WindDownEmbed

Status: PARTIAL

File: [`formal/WindDownEmbed.lean`](../../formal/WindDownEmbed.lean). Axiom audits: 6 qualified `#print axioms` (`WindDownEmbed.wind_delivers`, `WindDownEmbed.branch_delivers`, `WindDownEmbed.failure_path`, `WindDownEmbed.equilibrium_branches`, `WindDownEmbed.branch_delivers_witness`, `WindDownEmbed.branch_delivers_hf_drop_NEGATIVE`); `evidence/axioms/WindDownEmbed.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 4, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

**Question (538/543/552 OPEN):** Can the wind-down branch be embedded in the equilibrium economy, so that failure is priced?

**Answer:**

A failed project has per-unit salvage `a` and per-unit outside claims `c`. Its owners' per-unit payoff is set to `R = max(0, a − Σc)`. A successful project keeps its payoff `ρ`.

- `rest_scale`, `wind_delivers`: at capacity `X`, the wind-down of stage 538 pays claimants first. Owners are then paid by holding share, and each holder `h` receives exactly `R · u_hj`.
- `wind_claims`: claimants receive `min(Xa, X Σc)`.
- `wind_accounts`: the total is kept and every balance stays nonnegative.
- `branch_delivers`: each project ends in either settle or wind. In both branches, holder `h` receives exactly `R s j · u_hj`.
- `income_from_branches`: summed over projects, these receipts equal the stage-491 payoff `W` in household income.
- `withFailure`, `failure_step_exists`, `failure_path`: the stage-491 economy with failure payoffs meets all its hypotheses. So equilibria exist and the savings path is unique, with failure priced in.

**Scope:**
- The embedding is made in stage 491's `Economy`, which stage 524 builds on through `eco P`.
- Stage 524's tilt and pool layers act on these payoffs. I have not re-checked them in this draft.
- Remaining exclusion: joint failure of every project in some state (`hcov`). Stages 595–600 cover that case using cash.

**Overlap:** Stage 552 (FailureBranch) is accounting only, with shares read off the outcome. Stage 556 prices failure for one project only. Stage 649 adds the equilibrium-pricing link, for many projects with salvage net of claims. It does not duplicate either stage.

Limits (actual): `branch_delivers` assumes positive total holdings (`hv`) and, on failure, that the firm account holds salvage times capacity (`hf`); `failure_step_exists`/`failure_path` additionally assume `ρ ≥ 0` (`hρ`), some project paying in every state (`hcov`, excluding joint failure of every project in a state — stages 595–600 cover that with cash) and each project paying somewhere (`hpay`). Stage 524's tilt and pool layers are re-checked in stage 650, not here.

## Witness and NEGATIVE

`branch_delivers_witness`: one state, project, holder and claimant (`Fin 1`), failure with salvage `a = 2`, claims `c = 1` (so `Rf = 1`), holdings `v = 1`, firm account `st.f = 2`; `branch_delivers` applied by name. `branch_delivers_hf_drop_NEGATIVE`: same data with `hv` retained but `st.f = 0`, dropping `hf`; the wind-down credits the holder `0`, not `Rf * v h = 1`. The witness is the failure branch only; the success branch is `settle_delivers` in the headline file.
