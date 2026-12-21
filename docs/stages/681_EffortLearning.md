# Stage 681 — EffortLearning

Status: PARTIAL

File: [`formal/EffortLearning.lean`](../../formal/EffortLearning.lean). Axiom audits: 5 qualified `#print axioms` (`EffortLearning.mpath_exists_unique`, `EffortLearning.learn_bounded`, `EffortLearning.learn_geometric`, `EffortLearning.mpath_exists_unique_witness`, `EffortLearning.mpath_exists_unique_hd1_drop_NEGATIVE`); `evidence/axioms/EffortLearning.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Managers' contract value `m_j` becomes a state variable, learned from realised unit payoffs:
`m' = (1 − λ) m + λ R_s`, with `0 ≤ λ < 1`. The setup is `P X m`, and one period is stage 680's.

- `mpath_exists_unique`: there is exactly one path of (savings, holdings, contract values), and contract values stay positive.
- `learn_bounded`: if payoffs stay in `[lo, hi]`, so does `m`.
- `learn_geometric`: if payoffs do not vary by state, `m_t − r = (1 − λ)^t (m_0 − r)`.

OPEN: a within-period fixed point where `m` equals an equilibrium valuation. Convergence under random payoffs is argued on paper only.

Limits (actual): `mpath_exists_unique` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, learning-rate bounds `hl0 : ∀ j, 0 ≤ lr j` and `hl1 : ∀ j, lr j < 1`, and an admissible initial state `hp0` (savings positive, holdings nonnegative, contract values positive); the setup family `P X m` and the state sequence `ω` are supplied, and `Consistent` is not assumed by the path theorem. `learn_bounded` and `learn_geometric` assume a step path `hstep` plus supplied payoff bounds `hR` / constant payoff `hR` respectively. No within-period fixed point where `m` equals an equilibrium valuation (OPEN), and convergence under random payoffs is on paper only. The file header label is PARTIAL and this note already agreed.

## Witness and NEGATIVE

`mpath_exists_unique_witness`: one state/project/household, constant family `fun _ _ => unitSetup` (679's unit setup), depreciation and learning rate `1 / 2`, initial savings and holdings `1`, initial contract value `8`, shocks `fun _ => 0`; `mpath_exists_unique` applied by name. `mpath_exists_unique_hd1_drop_NEGATIVE`: same family, learning rate, initial state and shocks with depreciation `d = fun _ => 2`; `hl0`, `hl1` and `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
