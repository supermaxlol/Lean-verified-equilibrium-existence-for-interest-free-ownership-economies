# Stage 714 — EffortSelect

Status: PARTIAL

File: [`formal/EffortSelect.lean`](../../formal/EffortSelect.lean). Axiom audits: 5 qualified `#print axioms` (`EffortSelect.least_fix`, `EffortSelect.two_consistent`, `EffortSelect.effort_select`, `EffortSelect.effort_select_witness`, `EffortSelect.effort_select_hmono_drop_NEGATIVE`); `evidence/axioms/EffortSelect.txt` records no axioms for `least_fix` and only `propext`, `Classical.choice`, `Quot.sound` for the next 2, no `sorryAx`. The two witness/NEGATIVE audits are not yet recorded there: no compile was run in the backfill round. The file header label is PARTIAL and this note already said PARTIAL.

B1: effort consistency without contraction (704's open item).

## Results
1. `two_consistent`, `two_consistent_hyp`: a continuous, monotone valuation `Φ m = 1 + (m − 1)²` mapping [1,2] into itself with TWO consistent values (1 and 2). NEGATIVE: uniqueness genuinely fails without contraction.
2. `least_fix`, `greatest_fix` (Tarski on an order interval of any conditionally complete lattice) and `effort_select`: a monotone valuation on a box has a least and a greatest consistent contract value, a canonical selection.

## Not claimed / OPEN
- Monotonicity of the 507 valuation in `m` (assumed).

## Update 2026-12-02

The OPEN items above are kept as originally written. Later stages settled them as follows:

- Partly closed by 750: valuation monotone in m: fixed-control case only (vote-reactive case OPEN).
- Whatever the list does not cover stays OPEN.

## Update 2026-12-02 (stage 758)
758 `VoteMonotone` (compiled) covers the case where the control vote reacts to contract values. If favourites are
monotone in `m` and payoffs are nondecreasing in the voted profile, the valuation is monotone, and a least and a
greatest consistent value exist (`vote_effort_select`). If instead the vote cuts owner payoff as `m` rises,
monotonicity fails (`vote_not_mono`, NEGATIVE: valuation `m(1 − m)`).

## Witness and NEGATIVE

`effort_select_witness`: `J = Fin 1`, box `[1, 2]`, valuation `Φ2` with hypotheses from `two_consistent_hyp`; `effort_select` applied by name, plus the two distinct consistent values `1` and `2` from `two_consistent`. `effort_select_hmono_drop_NEGATIVE`: same box, valuation `fun m _ => if m 0 < 2 then 2 else 1`; `hlh`, `hmap` retained, named `hmono` dropped, and there is no consistent value at all, so both least and greatest selection conclusions fail.
