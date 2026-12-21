# Stage 699 — LimitedLiability

Status: PARTIAL

File: [`formal/LimitedLiability.lean`](../../formal/LimitedLiability.lean). Axiom audits: 5 qualified `#print axioms` (`LimitedLiability.split`, `LimitedLiability.fair_fee`, `LimitedLiability.ll_path`, `LimitedLiability.ll_path_witness`, `LimitedLiability.ll_path_hd1_drop_NEGATIVE`); `evidence/axioms/LimitedLiability.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

Running costs committed before the state, with limited liability (690 open item).

## Results
1. `split`: owner max(n−f,0) + supplier min(n,f) = n.
2. `shortfall_eq`, `shortfall_pos_iff`: the supplier's shortfall is positive exactly when the unit does not cover the fee.
3. `fair_fee`: a break-even fee exists iff the cost is at most the unit's expected payoff; `fee_ge`: the fee exceeds the cost.
4. `ll_path`: the loop with committed fees is 690's with oc = f; one path for every sequence of states.

## Not claimed / OPEN
- The supplier's own household problem.

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 720: supplier's own household problem.
- Nothing in this note stays OPEN.

Limits (actual): `ll_path` assumes depreciation `hd1 : ∀ j, d j ≤ 1`, retention `hl0 : 0 ≤ lam`, `hl1 : lam ≤ 1` and an admissible initial state `hp0 : Ok p0`; the setup family `P`, committed fee `f`, depreciation, retention, initial state and state sequence are supplied. `fair_fee` assumes `hπ`, `hn` and `hc : 0 ≤ c`; `fee_ge` assumes `hπ`, `hπ1` and expected break-even. The supplier's own household problem is not claimed. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

`ll_path_witness`: one state/project/household, family `fun _ => unitSetup` (679), fee, depreciation and retention `1 / 2`, initial savings, holdings and reserve `1`, states `fun _ => 0`; `ll_path` applied by name. `ll_path_hd1_drop_NEGATIVE`: same family, fee, retention, initial state and states with depreciation `2`; `hl0`, `hl1`, `hp0` retained, `hd1` dropped, and any first step forces next holdings `(1 - 2) * (1 + u 0 0) ≤ -1`, contradicting admissibility.
