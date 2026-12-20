# Stage 694 — EZPlan

Status: PARTIAL

File: [`formal/EZPlan.lean`](../../formal/EZPlan.lean). Axiom audits: 5 qualified `#print axioms` (`EZPlan.plan_bound`, `EZPlan.plan_attained`, `EZPlan.explicit_feasible`, `EZPlan.plan_bound_witness`, `EZPlan.plan_bound_hbound_drop_NEGATIVE`); `evidence/axioms/EZPlan.txt` records only `propext`, `Classical.choice`, `Quot.sound` for the first 3, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round.

The history-by-history plan theorem (677 open item).

## Results
1. `Val`: recursive Epstein–Zin value over histories; `Feas`: feasible policies; `Co`: the value coefficient along a history.
2. `plan_bound`: every feasible policy has Val ≤ Co·U(W), and ρ·Val > 0.
3. `plan_attained`: the explicit policy (rate from Co, shares from 693) attains the bound; `explicit_feasible`: it is feasible.
4. Hence the history-dependent plan is optimal among ALL feasible history-dependent policies.

## Not claimed / OPEN
- Environments that react to the household's own plan (695).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Closed by 695, 708: reacting environments.
- Nothing in this note stays OPEN.

Limits (actual): `plan_bound` assumes `hρ1 : ρ < 1`, `hρ0 : ρ ≠ 0`, `hβ : 0 < β`, monotonicity `hGmono` and positivity `hGpos` of each `G h`, nonnegative payoffs, positive best values `hm`, and the best-value bound `hbound` at every history — `hbound` is supplied here, not derived in this file (693 supplies existence of best portfolios, but no theorem in this file assembles them into `hbound`/`hMs` for an arbitrary environment). `plan_attained`/`explicit_feasible` likewise take the best portfolios `zs` and their properties (`hzs`, `hq`, `hMs`, `hzpay`) as hypotheses. Environments reacting to the household's own plan are 695, not this file. The file header label is PARTIAL; this note previously said PROVED and is corrected to PARTIAL to match.

## Witness and NEGATIVE

`plan_bound_witness`: one asset/state, `ρ = -1`, `β = 1`, `G h v = v 0`, prices/payoffs/best values identically `1`, policy consuming and holding `1 / 2`; `hbound` holds since `wt = Co ^ (-1) ≤ 1`, and `plan_bound` is applied by name. `plan_bound_hbound_drop_NEGATIVE`: same model and policy with `G h v = 2 * v 0`; all other hypotheses retained, `hbound` dropped (it fails at `n = 0`, `z = fun _ => 1`, reading `2 ≤ 1`), and the conclusion fails at `n = 1`, `h = []`, `W = 1` with value `-3 > -4 = Co 1 [] * U (-1) 1`.
