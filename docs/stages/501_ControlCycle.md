# Stage 501: ControlCycle

Status: PROVED

File: [`formal/ControlCycle.lean`](../../formal/ControlCycle.lean). Status: **compiled** (full compile against the repository imports: 0 errors, 13 clean audits, no sorryAx).

Label: **proved**, under the assumptions below.

Owners' control decisions inside the recurring cycle.

After issue and before the state is known, the owners of each project `j` vote, one unit one vote,
on a tilt `a_j ∈ [0,1]` from the issued payoffs `R` to an alternative design with payoffs `B`. The
pool is then voted on (equal votes) given the tilts, and the period ends as in stage 497.

(i) `control_undefeated`: the tilt used is in `[0,1]` and undefeated among the project's units.
(ii) `cstep_exists`, `cstep_pos`, `cstep_unique`, `cpath_exists_unique`: one period and one path;
     uniqueness needs payoffs from which holdings can be recovered (`hinj`), because votes are
     counted by units, and it is given the rules selecting among undefeated choices.
(iii) `caccounts`, `ctotal_step`: accounts and the bound on total savings with control decisions.
(iv) `majority_rules`: an owner with more than half of the units is never worse off than under any rival tilt.
(v) `control_anticipated`: when the alternative design is itself an issue `k` of the same market and
     `q_k ≤ q_j`, every owner weakly opposes any tilt of `j` towards `k`, whatever its beliefs. Then
     issue prices already anticipate the unanimous outcome, no tilt.

Limits: in (i)–(iv) each vote takes the other projects at their issued designs and issue prices do
not anticipate it; (v) covers anticipated prices only for designs that are themselves issued and
not dearer, and for private losses proportional to payoffs, without the additive founders' surplus.
## Witness/NEGATIVE backfill
- `cpath_exists_unique_witness`: stage-491 `EndogenousCycle.witnessEconomy` (payoffs `![![1, 3], ![1, 0]]`, so `hinj` is checked from the two wealth equations), `B = 1`, `z = 1/2`, `γ = 1`, initial savings `4`, constant realised state `0`; all hypotheses checked and `cpath_exists_unique` applied.
- `cpath_exists_unique_NEGATIVE`: same model with named hypothesis `hS0` dropped at initial savings `-4`; the conclusion's positivity clause already fails at `t = 0`.
- Composition: `cpath_exists_unique` composes `cstep_exists`/`cstep_pos`/`cstep_unique`, with tilts from `control_undefeated`. The anticipation limit in (v) is unchanged.
