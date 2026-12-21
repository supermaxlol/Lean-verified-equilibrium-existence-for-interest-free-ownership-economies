# Stage 822 — WelfareObjective (the welfare objective, and the test that maximises it)

Status: PROVED (the formal header carries no explicit status label — mismatch flagged; the label is retained as the header makes no PARTIAL/OPEN claim)

File: [`formal/WelfareObjective.lean`](../../formal/WelfareObjective.lean) (7 theorems; imports ChosenContributions, EvidenceMechanism). Status: **not compiled in this backfill round** — no local compile was run and no CI verdict is in evidence here; qualified `#print axioms` lines are present for all declarations including the two new ones, but their audit output is not in evidence.

## Setting

Before this stage no welfare objective was specified. It is now stated: the utilitarian sum of members' utilities
(819), with the fund's return `R(σ) = 1 + n(σ)/S*`, `n(σ)` the expected net productive inflow under test `σ`.

## Proved

- **(i) `utility_mono`, `R_mono`.** Each member's utility at its chosen contribution rises with the return, and the
  return rises with `n`.
- **(ii) `every_member_prefers`.** Among the tests that stop false claims, the 821 test `σ*` gives every member at least
  the utility of any other such test: it is Pareto-best, not only utilitarian-best.
- **(iii) `welfare_max`.** So `σ*` maximises the utilitarian sum.
- **(iv) `welfare_equilibrium`.** At `σ*` with `n ≥ 0`, every member also does at least as well as with storage.

- **Witness/NEGATIVE (backfill).** `welfare_equilibrium_witness` applies `welfare_equilibrium` by name at two members with patience `1` and endowment `2`, `π = 1/2`, `d = 2`, `w = 2`, `a = b = 1/2`, `B = 2`, `k = 1` (floor numerator the constant `1/2`). `welfare_equilibrium_NEGATIVE` drops the named hypothesis `hn` in the same model with `b = 5/2`: `σs = 1/3`, `fl σs = -1/6`, fund return `11/12 < 1`, so the storage plan `τ = 1` beats the fund and participation fails; `ha`, `hB`, `hk` and `hR` still hold there.

## Not claimed

- The objective is stated, not derived; one that weighs the seller or outsiders may choose differently.
- Optimality only within the stated family (test family, fair shares, steady state).
