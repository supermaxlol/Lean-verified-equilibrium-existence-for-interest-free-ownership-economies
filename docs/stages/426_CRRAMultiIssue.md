# Stage 426: CRRA households in the multi-issue equilibrium (existence, uniqueness, optimality)

Status: PROVED

File: [`formal/CRRAMultiIssue.lean`](../../formal/CRRAMultiIssue.lean). Status: **proved** (5 previously audited declarations, all `[propext, Classical.choice, Quot.sound]`, no errors, no warnings; 7 declarations with qualified `#print axioms` lines including the 2 witness/NEGATIVE declarations below, drafted and pending CI verification).

## Results
- `crra_optimal`: the CRRA saving formula of stage 425 is the household's optimum among
  interior plans on the budget line.
  - Holds for every γ > 0; log is γ = 1.
  - Proof: tangent-line inequality (stage 382 `concave_le`) plus the first-order condition
    (stage 425 `crra_foc`).
- The three stage-414 conditions hold for CRRA households:
  - `spend_le`: spending on an issue never exceeds wealth;
  - `low_point`: at a small enough price, demand exceeds the firm's unconstrained supply;
  - continuity is proved inside `crra_exists`.
- `crra_exists`: a joint equilibrium of any finite set of issues exists, with any finite
  nonempty set of CRRA households per issue (own wealth, patience and γ).
- `crra_exists_unique`: with stage 425, that equilibrium is unique.

## Not claimed
- Cross-price substitution between issues: budgets are segmented per issue, as in 425.
- Corner plans (zero consumption or zero holding).
- Multi-state payoffs inside 414. Stage 424 covers demand continuity there; stage-414
  existence with state-contingent payoffs is not assembled.

## Witness and NEGATIVE (four tests, drafted pending CI)
* Witness: `stage426_witness_crra_exists_unique` applies `crra_exists_unique` to two issues and two CRRA households per issue with explicit `θ = ![1,2]`, `K = ![3,4]` and wealth/patience/curvature matrices, giving a unique joint equilibrium.
* NEGATIVE: `stage426_negative_drop_theta_pos` drops `hθ` in the same model with `θ = ![0,2]`: issue `0` supplies `0` while CRRA demand there is positive, so no equilibrium exists.
* Hollow test: the witness conclusion is existence-and-uniqueness of an equilibrium price vector, and the NEGATIVE is non-existence in the same system; neither restates a hypothesis.
* Composition: OPEN. The witness does not compose the equilibrium with the household optimality statement `crra_optimal` at the equilibrium prices, and the NEGATIVE does not characterise existence when some `θ j = 0` but demand also vanishes. Label unchanged: PROVED.
