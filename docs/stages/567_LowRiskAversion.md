# Stage 567: LowRiskAversion

Status: NEGATIVE

File: [`formal/LowRiskAversion.lean`](../../formal/LowRiskAversion.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 6 clean audits, no sorryAx).

Label: **NEGATIVE**, under the assumptions below.

Utility for risk aversion γ ≤ 1, and why the level floor fails (Gap C).

Sequential existence (stage 390, `ConsumptionFloor.lean`) is proved for CRRA utility with `γ > 1`, where
`u γ c = −c^(1−γ)/(γ−1) ≤ 0` and `u → −∞` at `0`. That sign gives a consumption floor from utility levels alone.
Gap C asks for `γ ≤ 1`. This stage settles the utility side and pins down the obstruction:

(i) `u_strict`, `u_deriv`, `inada`: for `0 < γ < 1`, `u γ c = c^(1−γ)/(1−γ)` is strictly concave on `[0, ∞)`, has
    derivative `c^(−γ)` at `c > 0`, and the derivative blows up at `0` (Inada). Log utility (`γ = 1`): strict
    concavity and Inada (`log_strict`, `log_inada`). These are the γ-sensitive lemmas, re-proved.
(ii) `level_floor_fails`: for `0 < γ < 1` and any state probability `π ∈ (0, 1)`, every utility level `U` (for example
     that of the endowment) is reached by a bundle with **zero** consumption in that state. So, unlike `γ > 1`, a
     utility level gives no floor on consumption, which is the formal content of the obstruction.

Status: (i), (ii) PROVED. Gap C itself stays OPEN. A floor for `γ ≤ 1` must come from first-order
conditions under equilibrium prices, which needs the stage-390 architecture redesigned (a simplex normalisation of
spot and asset prices at each node), not a parameter change.

Witness/NEGATIVE backfill: `level_floor_fails_witness` applies `u_strict`/`level_floor_fails` at `γ = 1 / 2`, state probability `1 / 2`, level `10`. `level_floor_fails_NEGATIVE` drops `γ < 1` (`h1`) with `γ = 2`: utility is nonpositive, so level `1` is not reached with zero consumption in the state. Label unchanged: NEGATIVE for the level floor at `γ < 1`; Gap C OPEN as above.
